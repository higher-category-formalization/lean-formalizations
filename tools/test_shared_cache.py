"""Tiny offline CLI tests. No Lean, download, or real cache is used."""
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import shared_cache as cache

TOOL = Path(__file__).with_name("shared_cache.py")
REPO = "higher-category-formalization/lean-formalizations"
ORIGIN = f"https://github.com/{REPO}.git"
ROOT = ".lake/build/lib/lean/LeanFormalizations.olean"
TRACE = ".lake/build/lib/lean/LeanFormalizations/Example.olean.trace"
IR = ".lake/build/ir/LeanFormalizations/Example.c"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixture_git_env():
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_ATTR_NOSYSTEM="1", GIT_OPTIONAL_LOCKS="0",
               GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1",
               GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL="file", GIT_TEMPLATE_DIR="")
    return env


def fixture_git_command(*args):
    return ["git", "--no-pager", "--no-optional-locks",
            "-c", "core.fsmonitor=false", "-c", f"core.hooksPath={os.devnull}",
            "-c", "init.templateDir=", "-c", f"core.attributesFile={os.devnull}",
            "-c", "protocol.allow=never",
            "-c", "protocol.file.allow=always", *map(str, args)]


def git(root, *args):
    return subprocess.check_output(fixture_git_command("-C", root, *args),
        stderr=subprocess.STDOUT, text=True, timeout=15, env=fixture_git_env()).strip()


def commit(root):
    git(root, "add", ".")
    git(root, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "--no-gpg-sign", "-qm", "synthetic fixture")


class CacheCLI(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.work = Path(self.temp.name).resolve()
        self.src = self.work / "src"
        self.src.mkdir()
        git(self.src, "init", "-q", "--template=")
        git(self.src, "remote", "add", "origin", ORIGIN)
        (self.src / ".gitignore").write_text(".lake/\n")
        (self.src / "LeanFormalizations.lean").write_text("-- synthetic root\n")
        (self.src / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        (self.src / "lake-manifest.json").write_text('{"packages":[]}\n')
        (self.src / "lakefile.toml").write_text('name = "lean-formalizations"\n')
        commit(self.src)
        self.files = {ROOT: b"synthetic-root", TRACE: b"synthetic-trace",
                      IR: b"synthetic-c"}
        for name, data in self.files.items():
            file = self.src / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(data)
        self.receipt = self.work / "receipt.json"
        # Explicit synthetic fixture metadata, never a real build receipt.
        self.receipt.write_text(json.dumps({
            "repository": REPO, "commit": git(self.src, "rev-parse", "HEAD"),
            "tree": git(self.src, "rev-parse", "HEAD^{tree}"),
            "toolchain": "leanprover/lean4:v4.35.0",
            "lake_manifest_sha256": digest(self.src / "lake-manifest.json"),
            "producer": {"os": platform.system().lower(),
                         "arch": platform.machine().lower()},
            "scope": "official-shared-full",
            "checks": {"build_warning_fatal": "pass", "ledgers_lean": "pass",
                       "applicable_axiom_checks": "pass"},
            "evidence": "synthetic test only (no real verification)",
        }))
        self.output = self.work / "cache"

    def run_cli(self, *args, ok=True, env=None):
        result = subprocess.run([sys.executable, "-B", str(TOOL), *map(str, args)],
                                capture_output=True, text=True, timeout=20, env=env)
        if ok:
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout + result.stderr

    def pack(self, ok=True):
        return self.run_cli("pack", "--checkout", self.src, "--receipt", self.receipt,
                            "--output", self.output, "--idle-checkout", ok=ok)

    @property
    def manifest(self):
        return self.output / "manifest.json"

    def read_manifest(self):
        return json.loads(self.manifest.read_bytes())

    def save_manifest(self, m):
        self.manifest.write_text(json.dumps(m))

    def clone(self, name="dst"):
        dst = self.work / name
        # Local synthetic clone; never contacts the origin URL.
        subprocess.run(fixture_git_command("clone", "-q", "--local", "--no-hardlinks",
                                           "--template=", self.src, dst),
                       check=True, capture_output=True, timeout=15, env=fixture_git_env())
        git(dst, "remote", "set-url", "origin", ORIGIN)
        return dst

    def restore(self, dst, *flags, ok=True, expected_digest=None):
        return self.run_cli("restore", "--checkout", dst,
                            "--manifest", self.manifest,
                            "--manifest-sha256", expected_digest or digest(self.manifest),
                            "--idle-checkout", *flags, ok=ok)

    def sentinel(self, dst):
        path = dst / ".lake/build/keep-my-existing-build.txt"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"existing valuable build")
        return path

    def assert_old_preserved(self, dst, sentinel):
        self.assertEqual(sentinel.read_bytes(), b"existing valuable build")
        self.assertFalse((dst / ".lake/shared-cache.lock").exists())
        self.assertFalse(list((dst / ".lake").glob("build.backup-*")))

    def malicious_archive(self, entries, *, files=None, unpacked=None):
        m = self.read_manifest()
        archive = self.output / m["archive"]
        total = 0
        with tarfile.open(archive, "w:gz", format=tarfile.USTAR_FORMAT) as tar:
            for name, payload, kind in entries:
                entry = tarfile.TarInfo(name)
                entry.type = kind
                if kind == tarfile.SYMTYPE:
                    entry.linkname = "../../outside"
                    tar.addfile(entry)
                else:
                    entry.size = len(payload)
                    total += len(payload)
                    tar.addfile(entry, io.BytesIO(payload))
        m.update(bytes=archive.stat().st_size, sha256=digest(archive),
                 files=len(entries) if files is None else files,
                 unpacked_file_bytes=total if unpacked is None else unpacked)
        self.save_manifest(m)

    def test_identity_read_only(self):
        before = (self.src / ROOT).read_bytes()
        index = self.src / ".git/index"
        index_before = (index.read_bytes(), index.stat().st_mtime_ns)
        value = json.loads(self.run_cli("identity", "--checkout", self.src,
            env=dict(os.environ, GIT_DIR=str(self.work / "invalid-git-dir"))))
        receipt = json.loads(self.receipt.read_bytes())
        self.assertEqual(value, {key: receipt[key] for key in value})
        self.assertEqual(value["tree"], git(self.src, "rev-parse", "HEAD^{tree}"))
        self.assertEqual((self.src / ROOT).read_bytes(), before)
        self.assertEqual((index.read_bytes(), index.stat().st_mtime_ns), index_before)
        self.assertFalse((self.src / ".lake/shared-cache.lock").exists())

    def test_exact_round_trip_and_packages_untouched(self):
        report = self.pack()
        self.assertIn(digest(self.manifest), report)
        self.assertIn("no build run", report)
        dst = self.clone()
        package = dst / ".lake/packages/sentinel"
        package.parent.mkdir(parents=True)
        package.write_bytes(b"Mathlib dependency")
        report = self.restore(dst)
        self.assertIn("exact HEAD", report)
        self.assertIn("not a verified build", report)
        for name, data in self.files.items():
            self.assertEqual((dst / name).read_bytes(), data)
        self.assertEqual(package.read_bytes(), b"Mathlib dependency")
        self.assertFalse((dst / ".lake/shared-cache.lock").exists())

    def test_existing_refused_then_backup_preserved(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        self.assertIn("Existing build preserved", self.restore(dst, ok=False))
        self.assert_old_preserved(dst, sentinel)
        self.restore(dst, "--keep-backup")
        backups = list((dst / ".lake").glob("build.backup-*"))
        self.assertEqual(len(backups), 1)
        self.assertEqual((backups[0] / sentinel.name).read_bytes(), b"existing valuable build")
        self.assertEqual((dst / ROOT).read_bytes(), self.files[ROOT])

    def test_manifest_digest_mismatch(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        expected = digest(self.manifest)
        self.manifest.write_bytes(self.manifest.read_bytes() + b" ")
        self.assertIn("Manifest SHA-256", self.restore(dst, "--keep-backup", ok=False,
                                                        expected_digest=expected))
        self.assert_old_preserved(dst, sentinel)

    def test_archive_digest_mismatch(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        archive = self.output / self.read_manifest()["archive"]
        data = bytearray(archive.read_bytes())
        data[-1] ^= 1
        archive.write_bytes(data)
        self.assertIn("SHA-256 mismatch", self.restore(dst, "--keep-backup", ok=False))
        self.assert_old_preserved(dst, sentinel)

    def test_pack_output_exists_preserved(self):
        self.output.mkdir()
        marker = self.output / "valuable"
        marker.write_bytes(b"preserve")
        self.assertIn("Output directory must be new", self.pack(ok=False))
        self.assertEqual(marker.read_bytes(), b"preserve")
        self.assertFalse(self.manifest.exists())

    def test_pack_missing_root_refused(self):
        (self.src / ROOT).unlink()
        self.assertIn("root .olean is missing", self.pack(ok=False))
        self.assertFalse(self.manifest.exists())
        self.assertFalse((self.src / ".lake/shared-cache.lock").exists())

    def test_pack_requires_matching_receipt(self):
        receipt = json.loads(self.receipt.read_bytes())
        receipt["checks"]["ledgers_lean"] = "fail"
        self.receipt.write_text(json.dumps(receipt))
        self.assertIn("receipt", self.pack(ok=False))
        self.assertFalse(self.output.exists())

    def test_manifest_identity_and_receipt_mismatch(self):
        self.pack()
        dst = self.clone()
        original = self.read_manifest()
        for key, value in [
            ("repository", "other/repo"),
            ("toolchain", "leanprover/lean4:v4.36.0"),
            ("lake_manifest_sha256", "0"*64),
            ("producer", {"os": "other", "arch": "other"}),
            ("tree", "0"*40),
        ]:
            with self.subTest(field=key):
                m = dict(original, **{key: value})
                self.save_manifest(m)
                self.restore(dst, ok=False)
                self.assertFalse((dst / ".lake/build").exists())
        m = dict(original)
        m["receipt"] = dict(original["receipt"], evidence="altered fixture")
        self.save_manifest(m)
        self.assertIn("Receipt digest", self.restore(dst, ok=False))
        self.assertFalse((dst / ".lake/build").exists())

    def test_untrusted_member_types_paths_and_collisions(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        good = (ROOT, b"root", tarfile.REGTYPE)
        attacks = [
            (".lake/build/lib/lean/LeanFormalizations/../../outside.olean", b"x", tarfile.REGTYPE),
            ("/absolute.olean", b"x", tarfile.REGTYPE),
            (".lake/build/lib/lean/LeanFormalizations/evil.so", b"x", tarfile.REGTYPE),
            (".lake/build/lib/lean/LeanFormalizations/link.olean", b"", tarfile.SYMTYPE),
            (ROOT, b"duplicate", tarfile.REGTYPE),
            (".lake/build/lib/lean/LeanFormalizations/A/Test.olean", b"a", tarfile.REGTYPE),
        ]
        for attack in attacks[:-1]:
            with self.subTest(member=attack[0]):
                self.malicious_archive([good, attack])
                self.restore(dst, "--keep-backup", ok=False)
                self.assert_old_preserved(dst, sentinel)
        self.malicious_archive([good, attacks[-1],
            (".lake/build/lib/lean/LeanFormalizations/a/Other.olean", b"b", tarfile.REGTYPE)])
        self.assertIn("Case-colliding", self.restore(dst, "--keep-backup", ok=False))
        self.assert_old_preserved(dst, sentinel)
        self.assertFalse((self.work / "outside").exists())

    def test_extension_records_and_nonzero_trailer_refused(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        m = self.read_manifest()
        archive = self.output / m["archive"]
        with tarfile.open(archive, "w:gz", format=tarfile.PAX_FORMAT) as tar:
            entry = tarfile.TarInfo(ROOT)
            entry.pax_headers = {"comment": "synthetic extension"}
            entry.size = 4
            tar.addfile(entry, io.BytesIO(b"root"))
        m.update(bytes=archive.stat().st_size, sha256=digest(archive),
                 files=1, unpacked_file_bytes=4)
        self.save_manifest(m)
        self.assertIn("regular USTAR", self.restore(dst, "--keep-backup", ok=False))
        self.assert_old_preserved(dst, sentinel)
        raw = io.BytesIO()
        with tarfile.open(fileobj=raw, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            entry = tarfile.TarInfo(ROOT)
            entry.size = 4
            tar.addfile(entry, io.BytesIO(b"root"))
        archive.write_bytes(gzip.compress(raw.getvalue() + b"unexpected trailer"))
        m.update(bytes=archive.stat().st_size, sha256=digest(archive))
        self.save_manifest(m)
        self.assertIn("Non-zero data after tar terminator", self.restore(dst, "--keep-backup", ok=False))
        self.assert_old_preserved(dst, sentinel)

    def test_declared_count_and_expanded_bytes_checked(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        good = (ROOT, b"root", tarfile.REGTYPE)
        for params in ({"files": 2}, {"unpacked": 1}, {"unpacked": 9}):
            with self.subTest(params=params):
                self.malicious_archive([good], **params)
                self.restore(dst, "--keep-backup", ok=False)
                self.assert_old_preserved(dst, sentinel)

    def test_explicit_ancestor_warm_start_only_same_lock(self):
        self.pack()
        dst = self.clone()
        (dst / "LeanFormalizations.lean").write_text("-- newer synthetic source\n")
        commit(dst)
        self.assertIn("not exact HEAD", self.restore(dst, ok=False))
        self.assertIn("ancestor warm start", self.restore(dst, "--allow-ancestor"))
        self.assertEqual((dst / ROOT).read_bytes(), self.files[ROOT])
        other = self.clone("different-lock")
        (other / "lake-manifest.json").write_text('{"packages":["changed"]}\n')
        commit(other)
        self.assertIn("dependency lock", self.restore(other, "--allow-ancestor", ok=False))
        self.assertFalse((other / ROOT).exists())

    def test_dirty_checkout_refused(self):
        (self.src / "LeanFormalizations.lean").write_text("-- dirty\n")
        self.assertIn("Checkout must be clean", self.pack(ok=False))
        self.assertFalse(self.output.exists())

    def test_index_flags_hide_modified_file_but_identity_refuses(self):
        tracked = self.src / "lean-toolchain"
        original = tracked.read_bytes()
        for flag, undo in (("--assume-unchanged", "--no-assume-unchanged"),
                           ("--skip-worktree", "--no-skip-worktree")):
            with self.subTest(flag=flag):
                git(self.src, "update-index", flag, "lean-toolchain")
                tracked.write_bytes(b"leanprover/lean4:v9.9.9\n")
                self.assertIn("index flags", self.run_cli("identity", "--checkout", self.src,
                                                          ok=False))
                tracked.write_bytes(original)
                git(self.src, "update-index", undo, "lean-toolchain")
        self.assertFalse(self.output.exists())

    def test_ignored_source_cannot_hide_in_checkout(self):
        for name in ("LeanFormalizations/Hidden.lean", "LEANFORMALIZATIONS/Hidden.LEAN"):
            with self.subTest(name=name):
                exclude = self.src / ".git/info/exclude"
                exclude.parent.mkdir(parents=True, exist_ok=True)
                exclude.write_text(name + "\n")
                hidden = self.src / name
                hidden.parent.mkdir()
                hidden.write_text("-- hidden Lean source\n")
                self.assertIn("ignored source", self.run_cli("identity", "--checkout", self.src,
                                                             ok=False))
                hidden.unlink()
                hidden.parent.rmdir()

    def test_fixture_git_configuration_is_isolated(self):
        with patch.dict(os.environ, {"GIT_DIR": "/untrusted", "GIT_ALLOW_PROTOCOL": "https",
                                     "GIT_CONFIG_COUNT": "999", "GIT_TEMPLATE_DIR": "/untrusted"}):
            env = fixture_git_env()
        self.assertNotIn("GIT_DIR", env)
        self.assertNotIn("GIT_CONFIG_COUNT", env)
        self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "file")
        self.assertEqual(env["GIT_CONFIG_NOSYSTEM"], "1")
        self.assertEqual(env["GIT_ATTR_NOSYSTEM"], "1")
        self.assertEqual(env["GIT_CONFIG_GLOBAL"], os.devnull)
        self.assertEqual(env["GIT_TEMPLATE_DIR"], "")
        command = fixture_git_command("clone", "--local", "--template=", "source", "dest")
        self.assertIn(f"core.hooksPath={os.devnull}", command)
        self.assertIn("init.templateDir=", command)
        self.assertIn(f"core.attributesFile={os.devnull}", command)
        self.assertIn("protocol.allow=never", command)
        self.assertIn("protocol.file.allow=always", command)

    def test_promisor_and_external_filter_refused_before_status(self):
        git(self.src, "config", "remote.origin.promisor", "true")
        self.assertIn("Partial/promisor", self.run_cli("identity", "--checkout", self.src,
                                                       ok=False))
        git(self.src, "config", "--unset", "remote.origin.promisor")
        git(self.src, "config", "filter.synthetic.clean", "false")
        self.assertIn("External Git filters", self.run_cli("identity", "--checkout", self.src,
                                                           ok=False))
        git(self.src, "config", "--unset", "filter.synthetic.clean")
        self.assertEqual(json.loads(self.run_cli("identity", "--checkout", self.src))["repository"],
                         REPO)

    def test_unignored_output_rejected_before_pack(self):
        self.output = self.src / "unignored-output"
        self.assertIn("must be Git-ignored", self.pack(ok=False))
        self.assertFalse(self.output.exists())

    def test_install_second_rename_failure_rolls_back(self):
        dst = self.clone()
        sentinel = self.sentinel(dst)
        lake = dst / ".lake"
        staged = self.work / "stage"
        staged.mkdir()
        (staged / "new").write_bytes(b"new")
        real_rename = Path.rename
        def fail_staged(path, target):
            if path == staged:
                raise OSError("synthetic staged rename failure")
            return real_rename(path, target)
        with cache.cache_lock(lake, "restore") as backup:
            with patch.object(Path, "rename", fail_staged), self.assertRaisesRegex(
                    OSError, "synthetic staged rename failure"):
                cache.install(staged, lake / "build", backup, True)
            self.assertFalse(backup.exists())
        self.assert_old_preserved(dst, sentinel)
        self.assertEqual((staged / "new").read_bytes(), b"new")

    def test_failed_rollback_keeps_recovery_lock_and_backup(self):
        dst = self.clone()
        sentinel = self.sentinel(dst)
        lake = dst / ".lake"
        staged = self.work / "stage"
        staged.mkdir()
        real_rename = Path.rename
        with self.assertRaisesRegex(OSError, "synthetic rollback failure"):
            with cache.cache_lock(lake, "restore") as backup:
                def fail_both(path, target):
                    if path == staged:
                        raise OSError("synthetic staged rename failure")
                    if path == backup:
                        raise OSError("synthetic rollback failure")
                    return real_rename(path, target)
                with patch.object(Path, "rename", fail_both):
                    cache.install(staged, lake / "build", backup, True)
        self.assertFalse((lake / "build").exists())
        self.assertEqual((backup / sentinel.name).read_bytes(), b"existing valuable build")
        self.assertTrue((lake / "shared-cache.lock").is_file())

    def test_existing_lock_refused_and_not_removed(self):
        self.pack()
        dst = self.clone()
        sentinel = self.sentinel(dst)
        lock = dst / ".lake/shared-cache.lock"
        lock.write_text("synthetic interrupted lock")
        self.assertIn("Cache lock exists", self.restore(dst, "--keep-backup", ok=False))
        self.assertEqual(lock.read_text(), "synthetic interrupted lock")
        self.assertEqual(sentinel.read_bytes(), b"existing valuable build")

    def test_pack_and_restore_symlink_refused(self):
        link = self.src / ".lake/build/lib/lean/LeanFormalizations/link.olean"
        outside = self.work / "outside"
        outside.write_bytes(b"do not read or overwrite")
        try:
            link.symlink_to(outside)
        except (OSError, NotImplementedError):
            self.skipTest("Symlinks are unavailable")
        self.assertIn("Non-regular", self.pack(ok=False))
        self.assertFalse(self.output.exists())
        link.unlink()
        self.pack()
        dst = self.clone()
        (dst / ".lake").mkdir()
        (dst / ".lake/build").symlink_to(self.src / ".lake/build", target_is_directory=True)
        self.assertIn("Not a real directory", self.restore(dst, "--keep-backup", ok=False))
        self.assertTrue((dst / ".lake/build").is_symlink())
        self.assertEqual(outside.read_bytes(), b"do not read or overwrite")

    def test_idle_flag_is_explicit(self):
        result = self.run_cli("pack", "--checkout", self.src,
                              "--receipt", self.receipt, "--output", self.output, ok=False)
        self.assertIn("--idle-checkout", result)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
