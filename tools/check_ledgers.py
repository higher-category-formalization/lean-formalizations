"""Check both ledgers offline. Optionally reproduce the source index or check a PR."""
import argparse
import csv
import hashlib
import io
import json
import os
import tempfile
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
FIELDS = "ref kind subsection pdf_page printed_page status lean_declarations notes".split()
BOOKS = {
    "rv": (1097, 14, "b3cd978ce70aa3658eece88a7a899584e85f5010cc5b29d948366579eb2ff4b2",
           "8ac785955ea7b283eee2776a339441535af8ad95e602703a584c45a5945db02a"),
    "cisinski": (848, 16, "4ed13b761d9264c83403a464d1a3a2345b9319894a8709498aa52c731663d7fe",
                 "08f8e02841743168932384508a209cbc93ad604ce74000cc616013a3cd45c45d"),
}
COMPLETE = {"proved", "reused"}
KINDS = "Corollary|Definition|Example|Lemma|Notation|Proposition|Remark|Theorem"
RV = re.compile(r"^ *([A-Z0-9]+\.\d+\.(?:\d+|[ivxl]+))\.\s*("
                + KINDS + r"|Convention|Digression|Exercise|Non-Example|Observation|Preview|Warning)\b", re.M)
CIS = re.compile(r"^ *(?:(" + KINDS + r")\s*)?(\d+\.\d+\.\d+)(?=\s|$)", re.M)


def source_index(book, pdf):
    data = pdf.read_bytes()
    if hashlib.sha256(data).hexdigest() != BOOKS[book][2]:
        raise ValueError(f"{book}: wrong source edition")
    text = subprocess.run(["pdftotext", "-layout", "-enc", "UTF-8", "-", "-"],
                          input=data, stdout=subprocess.PIPE, check=True).stdout.decode()
    result = {}
    for page, content in enumerate(text.split("\f"), 1):
        for pair in (RV if book == "rv" else CIS).findall(content):
            ref, kind = pair if book == "rv" else reversed(pair)
            # The first occurrence starts a continuation line citing a later result.
            if book == "cisinski" and ref == "7.10.1" and page == 338:
                continue
            result.setdefault(ref, (kind or "Paragraph", page))
    return result


def read_rows(text):
    reader = csv.reader(io.StringIO(text))
    if next(reader, []) != FIELDS:
        raise ValueError("unexpected ledger header")
    rows = {}
    for fields in reader:
        if len(fields) != len(FIELDS) or fields[0] in rows:
            raise ValueError(f"duplicate or malformed ledger row at line {reader.line_num}")
        rows[fields[0]] = fields
    return rows


def validate(book, rows, pdf=None):
    size, offset, _, digest = BOOKS[book]
    metadata = [row[:5] for row in rows.values()]
    if len(rows) != size or hashlib.sha256(json.dumps(metadata).encode()).hexdigest() != digest:
        raise ValueError(f"{book}: source index changed. Check the edition and all numbered headings.")
    if pdf and source_index(book, pdf) != {r[0]: (r[1], int(r[3])) for r in rows.values()}:
        raise ValueError(f"{book}: source headings do not match")
    for ref, _, subsection, page, printed, status, names, note in rows.values():
        if subsection != ref.rsplit(".", 1)[0] or int(page) - offset != int(printed):
            raise ValueError(f"{book} {ref}: source coordinates")
        if status not in COMPLETE | {"planned", "blocked"}:
            raise ValueError(f"{book} {ref}: unknown status")
        if status != "planned" and not note.strip():
            raise ValueError(f"{book} {ref}: record scope or blocker")
        if status in COMPLETE and any(not n.strip() for n in names.split("|")):
            raise ValueError(f"{book} {ref}: missing Lean evidence")


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args], encoding="utf-8")


def check_changes(base, ledgers, body):
    # Scan only new citations. A citation can be a prerequisite or an analogy.
    added = "\n".join(line[1:] for line in git("diff", "-U0", base, "HEAD", "--",
                      "LeanFormalizations/*.lean", "RiehlVerity/*.lean").splitlines() if line.startswith("+") and not line.startswith("+++"))
    if not added:
        return
    for book, pattern in (("rv", r"Riehl.{1,12}Verity|elements\.pdf|\bRV[- ]\d"),
                          ("cisinski", r"Cisinski|CatLR\.pdf|\bCIS[- ]\d")):
        if not re.search(pattern, added + "\n" + body, re.I):
            continue
        path = f"docs/ledgers/{book}.csv"
        if not git("ls-tree", base, "--", path):
            continue  # Initial import.
        old = read_rows(git("show", f"{base}:{path}"))
        if old == ledgers[book] and not re.search(r"(?im)^Ledger: no change +\S.*", body):
            raise ValueError(f"Update {path} or explain a citation-only change in the PR "
                             "with 'Ledger: no change <reason>'.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--base")
    parser.add_argument("--event", type=Path)
    for book in BOOKS:
        parser.add_argument("--" + book, type=Path)
    args = parser.parse_args()
    ledgers = {}
    for book in BOOKS:
        path = ROOT / "docs" / "ledgers" / (book + ".csv")
        rows = ledgers[book] = read_rows(path.read_text(encoding="utf-8"))
        validate(book, rows, getattr(args, book))
        print(book, len(rows), "items,", sum(row[5] in COMPLETE for row in rows.values()), "covered")
    if args.lean:
        names = {n.strip() for rows in ledgers.values() for row in rows.values()
                 if row[5] in COMPLETE for n in row[6].split("|")}
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "names.txt"
            path.write_text("\n".join(sorted(names)) + "\n", encoding="utf-8")
            subprocess.run(["lake", "env", "lean", "tools/CheckLedger.lean"], cwd=ROOT,
                           env={**os.environ, "BOOK_DECLARATIONS": str(path)}, check=True)
        print(len(names), "distinct Lean declarations")
    if args.base:
        body = json.loads(args.event.read_text(encoding="utf-8"))["pull_request"]["body"] if args.event else ""
        check_changes(git("merge-base", args.base, "HEAD").strip(), ledgers, body or "")


if __name__ == "__main__":
    main()
