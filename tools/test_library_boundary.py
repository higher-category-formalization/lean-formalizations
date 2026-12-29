"""Static import boundary checked by the source-ledgers workflow."""
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]
SHARED = "LeanFormalizations"
RV = "RiehlVerity"
IMPORT = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
    r"((?:LeanFormalizations|RiehlVerity)(?:\.\w+)*)", re.MULTILINE
)


class LibraryBoundary(unittest.TestCase):
    def test_local_imports(self):
        for lib in (SHARED, RV):
            root = ROOT / (lib + ".lean")
            for path in [root, *(ROOT / lib).rglob("*.lean")]:
                imports = IMPORT.findall(path.read_text(encoding="utf-8"))
                if path == root and lib == RV:
                    self.assertIn(SHARED, imports)
                for name in imports:
                    if lib == SHARED:
                        self.assertEqual(name.split(".")[0], SHARED, str(path))
                    target = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
                    self.assertTrue(target.is_file(), f"{path} imports missing {name}")
