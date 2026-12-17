"""Compare the RESULT lines of a fresh run with the stored ones.

    python3 compare_results.py UNIT FILE

Every line must match a stored line exactly, and every certificate with a
stored line must appear. Exit code 1 otherwise.
"""
import re
import sys
from pathlib import Path


def results(text):
    return {line for line in text.splitlines() if line.startswith("RESULT ")}


def names(lines):
    return {re.search(r"certificate=(\S+)", line).group(1) for line in lines}


def main():
    unit, path = sys.argv[1], Path(sys.argv[2])
    folder = Path(__file__).resolve().parent / "verifier" / "certs" / unit / "out"
    stored = set()
    for item in sorted(folder.rglob("*")):
        if item.is_file():
            stored |= results(item.read_text(encoding="utf8", errors="replace"))
    fresh = results(path.read_text(encoding="utf8"))
    problems = [f"not among the stored lines: {line}" for line in sorted(fresh - stored)]
    problems += [f"no fresh line for {name}" for name in sorted(names(stored) - names(fresh))]
    problems += [f"not closed: {line}" for line in sorted(fresh) if " status=CLOSED " not in line]
    if problems or not fresh:
        raise SystemExit("\n".join(problems) or "no RESULT line")
    print(f"{len(fresh)} of {len(fresh)} result lines equal the stored ones")


if __name__ == "__main__":
    main()
