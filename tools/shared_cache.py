#!/usr/bin/env python3
"""Local, explicit Shared Lean cache transport. No network or build is run.

Design reference: HTT Book tools/get-cache.py at 48e5f637ba18d44dd7651abf96d6221093d82548
(higher-category-formalization/higher-topos-theory): staged restore,
same-volume backup, bounded artifact allowlist and separate trust decision.
This client uses an explicit local manifest/digest and the Shared repository's
own exact lock; it does not contact the Book's publisher.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import zlib

REPO = "higher-category-formalization/lean-formalizations"
SCHEMA = 1
MAX_META = 64 * 1024
MAX_ARCHIVE = 5 * 1024**3
MAX_UNPACKED = 20 * 1024**3
MAX_FILES = 300_000
MAX_PATH_PARTS = 16
DISK_OVERHEAD_PER_FILE = MAX_PATH_PARTS * 4096
MARGIN = 64 * 1024**2
CHUNK = 1024**2
SUFFIXES = (".olean", ".ilean", ".private", ".server", ".trace",
            ".ir", ".sig", ".c", ".hash")
ROOT_OLEAN = ".lake/build/lib/lean/LeanFormalizations.olean"
CHECKS = {"build_warning_fatal": "pass", "ledgers_lean": "pass",
          "applicable_axiom_checks": "pass"}
IDENTITY = {"repository", "commit", "tree", "toolchain",
            "lake_manifest_sha256", "producer"}


def fail(message):
    raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            fail("Duplicate JSON key")
        result[key] = value
    return result


def parse_json(data):
    value = json.loads(data, object_pairs_hook=unique_object)
    if not isinstance(value, dict):
        fail("Expected a JSON object")
    return value


@contextmanager
def regular_reader(path):
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode):
        fail(f"Not a regular file: {path.name}")
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_BINARY", 0) |
                 getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as handle:
        opened = os.fstat(handle.fileno())
        if (not stat.S_ISREG(opened.st_mode) or
                (before.st_dev, before.st_ino) != (opened.st_dev, opened.st_ino)):
            fail(f"File changed while opening: {path.name}")
        yield handle


def bounded_file(path, limit=MAX_META):
    with regular_reader(path) as handle:
        data = handle.read(limit + 1)
    if len(data) > limit:
        fail(f"File exceeds limit: {path.name}")
    return data


def git(root, *args, raw=False, optional=False):
    # No inherited checkout/index/replace-object redirection or transport
    # credentials. Do not refresh the index during a read-only identity probe.
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1",
               GIT_ALLOW_PROTOCOL="", GIT_TERMINAL_PROMPT="0",
               GIT_NO_REPLACE_OBJECTS="1", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull)
    result = subprocess.run(
        ["git", "--no-pager", "--no-optional-locks", "-c", "core.fsmonitor=false",
         "-c", "protocol.allow=never", "-C", str(root), *args],
        check=False, capture_output=True, timeout=30, env=env,
    )
    if result.returncode:
        if optional and result.returncode in (1, 2):
            return None
        fail(f"Git check failed: {args[0]}")
    return result.stdout if raw else result.stdout.decode().strip()


def git_blob(root, commit, path):
    obj = f"{commit}:{path}"
    size = git(root, "cat-file", "-s", obj)
    if not re.fullmatch(r"[0-9]{1,6}", size) or int(size) > MAX_META:
        fail(f"Git metadata blob exceeds limit: {path}")
    data = git(root, "cat-file", "blob", obj, raw=True)
    if len(data) != int(size):
        fail(f"Git metadata blob length mismatch: {path}")
    return data


def producer():
    return {"os": platform.system().lower(), "arch": platform.machine().lower()}


def check_hex(value, length):
    return isinstance(value, str) and re.fullmatch(f"[a-f0-9]{{{length}}}", value)


def read_identity(root):
    if Path(git(root, "rev-parse", "--show-toplevel")).resolve() != root:
        fail("Use the root of the Shared checkout")
    if git(root, "config", "--includes", "--get-regexp",
           r"^extensions\.partialclone$|^remote\..*\.(promisor|partialclonefilter)$",
           optional=True) is not None:
        fail("Partial/promisor checkout unsupported; no lazy object fetch is allowed")
    if git(root, "config", "--includes", "--get-regexp",
           r"^filter\..*\.(clean|smudge|process)$", optional=True) is not None:
        fail("External Git filters unsupported for offline identity verification")
    flags = git(root, "ls-files", "-v", "-z", raw=True)
    if any(entry and (entry[:1] == b"S" or entry[:1].islower())
           for entry in flags.split(b"\x00")):
        fail("Checkout contains assume-unchanged or skip-worktree index flags")
    ignored = git(root, "ls-files", "--others", "--ignored", "--exclude-standard",
                  "-z", "--", ":(icase)LeanFormalizations", ":(icase)LeanFormalizations.lean",
                  ":(icase)lakefile.lean", ":(icase)lakefile.toml", ":(icase)lean-toolchain",
                  ":(icase)lake-manifest.json", raw=True)
    if any(name.lower().endswith(b".lean") or name.lower() in
           (b"lakefile.toml", b"lean-toolchain", b"lake-manifest.json")
           for name in ignored.split(b"\x00") if name):
        fail("Checkout contains ignored source or dependency files")
    official_urls = {
        f"https://github.com/{REPO}", f"https://github.com/{REPO}.git",
        f"git@github.com:{REPO}", f"git@github.com:{REPO}.git",
        f"ssh://git@github.com/{REPO}", f"ssh://git@github.com/{REPO}.git",
    }
    if not any(git(root, "remote", "get-url", name, optional=True) in official_urls
               for name in ("origin", "upstream")):
        fail("No origin/upstream identifying the official Shared repository")
    if git(root, "status", "--porcelain", "--untracked-files=normal"):
        fail("Checkout must be clean (including untracked source files)")
    for name in ("LeanFormalizations.lean", "lakefile.toml"):
        if not stat.S_ISREG((root / name).lstat().st_mode):
            fail("Not a Shared source checkout")
    tool_data = bounded_file(root / "lean-toolchain")
    lock_data = bounded_file(root / "lake-manifest.json")
    toolchain = tool_data.decode().strip()
    if not re.fullmatch(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(?:[-.][\w.-]+)?", toolchain):
        fail("Invalid pinned Lean toolchain")
    commit = git(root, "rev-parse", "HEAD")
    tree = git(root, "rev-parse", "HEAD^{tree}")
    if not check_hex(commit, 40) or not check_hex(tree, 40):
        fail("Unsupported Git object format")
    if (git_blob(root, commit, "lean-toolchain") != tool_data or
            git_blob(root, commit, "lake-manifest.json") != lock_data):
        fail("Working toolchain or dependency lock differs from exact HEAD")
    return {
        "repository": REPO,
        "commit": commit,
        "tree": tree,
        "toolchain": toolchain,
        "lake_manifest_sha256": sha(lock_data),
        "producer": producer(),
    }


def check_receipt(receipt, identity):
    if (set(receipt) != IDENTITY | {"scope", "checks", "evidence"}
            or any(receipt.get(k) != identity[k] for k in IDENTITY)
            or receipt.get("scope") != "official-shared-full"
            or receipt.get("checks") != CHECKS
            or not isinstance(receipt.get("evidence"), str)
            or not 0 < len(receipt["evidence"].strip()) <= 2048):
        fail("Producer receipt does not match exact identity and required check metadata")


def safe_dir(path, create=False):
    if create and not os.path.lexists(path):
        path.mkdir(mode=0o700)
    if not stat.S_ISDIR(path.lstat().st_mode):
        fail(f"Not a real directory: {path.name}")


@contextmanager
def cache_lock(lake, operation):
    lock = lake / "shared-cache.lock"
    backup = lake / f"build.backup-{time.time_ns()}"
    if os.path.lexists(backup):
        fail("Backup path already exists")
    try:
        handle = lock.open("x", encoding="utf-8")
    except FileExistsError:
        fail("Cache lock exists; confirm the process exited and recover any "
             "recorded backup before removing it manually")
    locked = os.fstat(handle.fileno())
    try:
        with handle:
            handle.write(f"PID {os.getpid()}\nOperation: {operation}\nBackup: {backup}\n")
            handle.flush()
            os.fsync(handle.fileno())
        yield backup
    finally:
        if backup.exists() and not (lake / "build").exists():
            print(f"Recovery required: preserve {lock}; restore {backup} to build.",
                  file=sys.stderr)
        else:
            try:
                current = lock.lstat()
            except FileNotFoundError:
                fail("Cache lock was removed during operation; inspect the checkout")
            if (locked.st_dev, locked.st_ino) != (current.st_dev, current.st_ino):
                fail("Cache lock changed during operation; leave it for recovery")
            lock.unlink()


def member_parts(name):
    parts = name.split("/")
    if (len(name) > 1024 or len(parts) > MAX_PATH_PARTS or any(
            not re.fullmatch(r"[A-Za-z0-9_.+-]+", part) or
            part in (".", "..") or part.endswith(".") or
            re.fullmatch(r"(?i:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?", part)
            for part in parts)):
        fail("Unsafe archive member name")
    if parts[:4] == [".lake", "build", "lib", "lean"]:
        module = parts[4:]
    elif parts[:3] == [".lake", "build", "ir"]:
        module = parts[3:]
    else:
        fail("Archive member outside Shared build artifacts")
    if (not module or
            not (module[0] == "LeanFormalizations" or
                 module[0].startswith("LeanFormalizations.")) or
            not module[-1].endswith(SUFFIXES)):
        fail("Not an allowed Shared Lean artifact")
    return parts


def unique_member(parts, seen, prefixes):
    name = "/".join(parts)
    if name in seen:
        fail("Duplicate archive member")
    seen.add(name)
    for i in range(1, len(parts) + 1):
        prefix = "/".join(parts[:i])
        key = prefix.casefold()
        if prefixes.setdefault(key, prefix) != prefix:
            fail("Case-colliding archive members")


def check_space(path, required):
    free = shutil.disk_usage(path).free
    if free < required:
        fail(f"Insufficient space: need {required:,}, have {free:,} bytes")


def list_artifacts(root):
    build = root / ".lake" / "build"
    safe_dir(build)
    files = []
    total = 0
    seen, prefixes = set(), {}
    def walk_error(error):
        raise error

    for base in (build / "lib" / "lean", build / "ir"):
        if not os.path.lexists(base):
            continue
        for parent in (base, *[p for p in base.parents if p != root and root in p.parents]):
            safe_dir(parent)
        for directory, dirs, filenames in os.walk(base, followlinks=False, onerror=walk_error):
            dirs.sort()
            for name in dirs:
                safe_dir(Path(directory) / name)
            for name in sorted(filenames):
                path = Path(directory) / name
                st = path.lstat()
                if not stat.S_ISREG(st.st_mode):
                    fail("Non-regular build artifact (including symlink)")
                if path.name.endswith(SUFFIXES):
                    rel = path.relative_to(root).as_posix()
                    parts = member_parts(rel)
                    unique_member(parts, seen, prefixes)
                    files.append((path, rel, st.st_size))
                    total += st.st_size
                    if len(files) > MAX_FILES or total > MAX_UNPACKED:
                        fail("Shared build output exceeds cache limits")
    if not any(rel == ROOT_OLEAN and size > 0 for _, rel, size in files):
        fail("Nonempty Shared root .olean is missing")
    return files, total


def file_digest(path, limit=MAX_ARCHIVE):
    digest, size = hashlib.sha256(), 0
    with regular_reader(path) as handle:
        while chunk := handle.read(CHUNK):
            size += len(chunk)
            if size > limit:
                fail("Archive exceeds size limit")
            digest.update(chunk)
    return size, digest.hexdigest()


class BoundedWriter:
    """Stop compression before an oversized archive is allocated."""
    def __init__(self, handle, limit):
        self.handle = handle
        self.remaining = limit

    def write(self, data):
        if len(data) > self.remaining:
            fail("Compressed archive exceeds size limit")
        count = self.handle.write(data)
        if count != len(data):
            fail("Short archive write")
        self.remaining -= count
        return count

    def __getattr__(self, name):
        return getattr(self.handle, name)


def pack(args, root, identity):
    receipt_path = args.receipt.absolute()
    if receipt_path.parent.resolve(strict=True) != receipt_path.parent:
        fail("Use a receipt path with no symlink or parent traversal")
    receipt = parse_json(bounded_file(receipt_path))
    check_receipt(receipt, identity)
    lake = root / ".lake"
    safe_dir(lake)
    requested = args.output.absolute()
    parent = requested.parent.resolve(strict=True)
    safe_dir(parent)
    if parent != requested.parent:
        fail("Use an output path with no symlink or parent traversal")
    out = parent / requested.name
    build = lake / "build"
    if os.path.lexists(out) or out == build or build in out.parents:
        fail("Output directory must be new and outside the active build")
    if root in out.parents and git(root, "check-ignore", "-q", "--",
                                  out.relative_to(root).as_posix(), optional=True) is None:
        fail("Output inside checkout must be Git-ignored")
    with cache_lock(lake, "pack"):
        files, total = list_artifacts(root)
        check_space(out.parent, total + len(files)*DISK_OVERHEAD_PER_FILE + MARGIN)
        out.mkdir(mode=0o700)
        archive = f"shared-{identity['commit']}.tar.gz"
        with (out / archive).open("xb") as dest:
            with tarfile.open(fileobj=BoundedWriter(dest, MAX_ARCHIVE),
                              mode="w:gz", compresslevel=3, format=tarfile.USTAR_FORMAT) as tar:
                for path, rel, size in files:
                    # Only regular artifact bytes, never host permissions or links.
                    if path.resolve(strict=True) != path:
                        fail("Build artifact path changed or contains a symlink")
                    with regular_reader(path) as source:
                        if os.fstat(source.fileno()).st_size != size:
                            fail("Build changed during packing")
                        entry = tarfile.TarInfo(rel)
                        entry.mode, entry.size = 0o644, size
                        tar.addfile(entry, source)
        count, digest = file_digest(out / archive)
        if read_identity(root) != identity:
            fail("Checkout identity changed during packing")
        manifest = dict(identity, schema=SCHEMA, archive=archive, bytes=count,
                        files=len(files), unpacked_file_bytes=total, sha256=digest,
                        receipt=receipt, receipt_sha256=sha(json_bytes(receipt)))
        data = json_bytes(manifest)
        with (out / "manifest.json").open("xb") as handle:
            handle.write(data)
        print("Manifest SHA-256:", sha(data))
        print("Packed", len(files), "Shared artifacts. Receipt metadata matched; no build run.")


def validate_manifest(m, root, identity, allow_ancestor):
    fields = IDENTITY | {"schema", "archive", "bytes", "files",
                         "unpacked_file_bytes", "sha256", "receipt", "receipt_sha256"}
    if (set(m) != fields or type(m["schema"]) is not int or m["schema"] != SCHEMA or
            not check_hex(m["commit"], 40) or not check_hex(m["tree"], 40) or
            not check_hex(m["sha256"], 64) or
            m["archive"] != f"shared-{m['commit']}.tar.gz" or
            any(type(m[k]) is not int or not 0 < m[k] <= limit for k, limit in (
                ("bytes", MAX_ARCHIVE), ("files", MAX_FILES),
                ("unpacked_file_bytes", MAX_UNPACKED)))):
        fail("Invalid Shared cache manifest")
    if any(m[k] != identity[k] for k in ("repository", "toolchain",
                                        "lake_manifest_sha256", "producer")):
        fail("Repository, toolchain, dependency lock or producer platform differs")
    if (git(root, "rev-parse", m["commit"] + "^{commit}") != m["commit"] or
            git(root, "rev-parse", m["commit"] + "^{tree}") != m["tree"]):
        fail("Cache commit/tree does not match locally available Git objects")
    if (git_blob(root, m["commit"], "lean-toolchain").decode().strip() != m["toolchain"] or
            sha(git_blob(root, m["commit"], "lake-manifest.json")) != m["lake_manifest_sha256"]):
        fail("Cache revision's Git toolchain or dependency lock differs")
    warm = m["commit"] != identity["commit"]
    if warm and (not allow_ancestor or
                 git(root, "merge-base", "--is-ancestor", m["commit"],
                     identity["commit"], optional=True) is None):
        fail("Cache is not exact HEAD or an explicitly allowed ancestor")
    if not isinstance(m["receipt"], dict) or sha(json_bytes(m["receipt"])) != m["receipt_sha256"]:
        fail("Receipt digest mismatch")
    check_receipt(m["receipt"], {k: m[k] for k in IDENTITY})
    return warm


def stage_archive(original, staged, m):
    digest, size = hashlib.sha256(), 0
    with regular_reader(original) as src, staged.open("xb") as dst:
        while chunk := src.read(CHUNK):
            size += len(chunk)
            if size > m["bytes"]:
                fail("Oversized archive")
            digest.update(chunk)
            dst.write(chunk)
    if size != m["bytes"] or digest.hexdigest() != m["sha256"]:
        fail("Archive length or SHA-256 mismatch")


class BoundedReader:
    """Bound decompressed tar metadata and padding too, not just file sizes."""
    def __init__(self, stream, limit):
        self.stream = stream
        self.remaining = limit

    def read(self, count=-1):
        if count < 0 or count > self.remaining + 1:
            count = self.remaining + 1
        data = self.stream.read(min(count, CHUNK))
        self.remaining -= len(data)
        if self.remaining < 0:
            fail("Expanded tar including metadata exceeds limit")
        return data


def read_exact(reader, size):
    """Read a small bounded fixed-size tar header/padding block."""
    data = bytearray()
    while len(data) < size:
        chunk = reader.read(size - len(data))
        if not chunk:
            fail("Truncated tar stream")
        data.extend(chunk)
    return bytes(data)


def read_regular_ustar_header(reader):
    zero = bytes(512)
    header = read_exact(reader, 512)
    if header == zero:
        if read_exact(reader, 512) != zero:
            fail("Malformed tar terminator")
        while chunk := reader.read(CHUNK):
            if chunk.strip(b"\x00"):
                fail("Non-zero data after tar terminator")
        return None
    if (header[156:157] not in (tarfile.REGTYPE, tarfile.AREGTYPE) or
            header[257:265] != tarfile.POSIX_MAGIC):
        fail("Only regular USTAR members are supported (no extension records or links)")
    member = tarfile.TarInfo.frombuf(header, encoding="utf-8", errors="strict")
    if member.type not in (tarfile.REGTYPE, tarfile.AREGTYPE) or member.linkname:
        fail("Not a regular USTAR file")
    return member


def unpack(staged, work, m):
    count = total = 0
    seen, prefixes = set(), {}
    limit = m["unpacked_file_bytes"] + m["files"] * 4096 + MARGIN
    with gzip.open(staged, "rb") as stream:
        bounded = BoundedReader(stream, limit)
        # Read USTAR headers ourselves rather than letting tarfile parse
        # attacker-controlled PAX/GNU long-name/sparse metadata. Only ordinary
        # regular-file data is accepted; no tar extraction API is used.
        while True:
            member = read_regular_ustar_header(bounded)
            if member is None:
                break
            parts = member_parts(member.name)
            unique_member(parts, seen, prefixes)
            count += 1
            total += member.size
            if (member.size < 0 or count > m["files"] or
                    total > m["unpacked_file_bytes"]):
                fail("Invalid tar member size or count")
            target = work.joinpath(*parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            remaining = member.size
            with target.open("xb") as dst:
                while remaining:
                    chunk = bounded.read(min(CHUNK, remaining))
                    if not chunk:
                        fail("Truncated tar member")
                    if dst.write(chunk) != len(chunk):
                        fail("Short cache write")
                    remaining -= len(chunk)
            padding = read_exact(bounded, (-member.size) % 512)
            if padding.strip(b"\x00"):
                fail("Non-zero tar member padding")
    if (count != m["files"] or total != m["unpacked_file_bytes"] or
            ROOT_OLEAN not in seen or (work / ROOT_OLEAN).stat().st_size == 0):
        fail("Incomplete Shared archive")

def install(staged_build, build, backup, keep_backup):
    if os.path.lexists(build):
        safe_dir(build)
        if not keep_backup:
            fail("Existing build preserved; use --keep-backup only on an idle checkout")
        if os.path.lexists(backup):
            fail("Backup already exists")
        build.rename(backup)
    try:
        staged_build.rename(build)
    except BaseException:
        if backup.exists() and not os.path.lexists(build):
            backup.rename(build)
        raise
    if backup.exists():
        print("Previous build preserved at", backup)


def restore(args, root, identity):
    path = args.manifest.absolute()
    if path.parent.resolve(strict=True) != path.parent:
        fail("Use a manifest path with no symlink or parent traversal")
    data = bounded_file(path)
    if not check_hex(args.manifest_sha256, 64) or sha(data) != args.manifest_sha256:
        fail("Manifest SHA-256 does not match separately trusted digest")
    m = parse_json(data)
    warm = validate_manifest(m, root, identity, args.allow_ancestor)
    lake = root / ".lake"
    safe_dir(lake, create=True)
    with cache_lock(lake, "restore") as backup:
        build = lake / "build"
        if os.path.lexists(build):
            safe_dir(build)
            if not args.keep_backup:
                fail("Existing build preserved; use --keep-backup only on an idle checkout")
        check_space(lake, m["bytes"] + m["unpacked_file_bytes"] + m["files"]*DISK_OVERHEAD_PER_FILE + MARGIN)
        with tempfile.TemporaryDirectory(prefix="shared-cache-", dir=lake) as tmp:
            work = Path(tmp)
            stage = work / "archive.tar.gz"
            stage_archive(path.parent / m["archive"], stage, m)
            unpack(stage, work, m)
            if read_identity(root) != identity:
                fail("Checkout identity changed during restore")
            install(work / ".lake" / "build", build, backup, args.keep_backup)
    print("Installed", m["files"], "files;", "ancestor warm start" if warm else "exact HEAD",
          ". Cache metadata is not a verified build. Lake must check freshness.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    ident = commands.add_parser("identity", help="Print read-only source/lock/producer metadata")
    ident.add_argument("--checkout", type=Path, default=Path.cwd())
    p = commands.add_parser("pack")
    p.add_argument("--receipt", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    r = commands.add_parser("restore")
    r.add_argument("--manifest", required=True, type=Path)
    r.add_argument("--manifest-sha256", required=True)
    r.add_argument("--allow-ancestor", action="store_true")
    r.add_argument("--keep-backup", action="store_true")
    for sub in (p, r):
        sub.add_argument("--checkout", type=Path, default=Path.cwd())
        sub.add_argument("--idle-checkout", required=True, action="store_true",
                         help="Confirm Lean and Lake are stopped in this checkout")
    args = parser.parse_args()
    try:
        root = args.checkout.resolve(strict=True)
        identity = read_identity(root)
        if args.command == "identity":
            print(json.dumps(identity, indent=2, sort_keys=True))
        else:
            (pack if args.command == "pack" else restore)(args, root, identity)
        return 0
    except (OSError, ValueError, EOFError, RecursionError, zlib.error,
            tarfile.TarError, subprocess.SubprocessError) as exc:
        print(f"Shared cache refused: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
