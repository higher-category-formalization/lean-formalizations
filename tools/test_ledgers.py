import unittest
from unittest.mock import patch

import check_ledgers as c


class LedgerTests(unittest.TestCase):
    def test_indexes(self):
        for book in c.BOOKS:
            text = (c.ROOT / "docs" / "ledgers" / (book + ".csv")).read_text(encoding="utf-8")
            rows = c.read_rows(text)
            c.validate(book, rows)
            with self.assertRaises(ValueError):
                c.read_rows(text + text.splitlines()[1])
            row = next(row for row in rows.values() if row[5] in c.COMPLETE)
            row[6] = ""
            with self.assertRaisesRegex(ValueError, "evidence"):
                c.validate(book, rows)
            row[1] = "Other"
            with self.assertRaisesRegex(ValueError, "index"):
                c.validate(book, rows)

    def test_new_citation(self):
        header = ",".join(c.FIELDS)
        for book, citation in [("rv", "Riehl–Verity"), ("cisinski", "CatLR.pdf")]:
            for body, changed in [("", False), ("Ledger: no change background only", False), ("", True)]:
                with patch.object(c, "git", side_effect=["+" + citation, "tracked", header]):
                    ledgers = {book: {"new": []} if changed else {}}
                    if not body and not changed:
                        with self.assertRaisesRegex(ValueError, book):
                            c.check_changes("base", ledgers, body)
                    else:
                        c.check_changes("base", ledgers, body)
