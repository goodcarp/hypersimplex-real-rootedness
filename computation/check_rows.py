"""Read both sets of sign records and check their coverage and consistency.

Run with no arguments for the archived CSV files. Optionally pass --fresh
followed by the output of engine2 strip 3 128 2 22 for an additional check.
This program reads rows. It does not calculate signs.
"""
import argparse
import csv
import hashlib
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STRIPS = (
    ("ranks_2_5_below_64k.csv", 2, 5, 2, 64),
    ("ranks_6_64_below_64k.csv", 6, 64, 2, 64),
    ("ranks_65_128_below_13k.csv", 65, 128, 2, 13),
    ("ranks_65_128_13k_to_22k.csv", 65, 128, 13, 22),
)
EXCEPTION = (2, 4)


def require(ok, message):
    if not ok:
        raise SystemExit(f"Row check failed at {message}")


def degree(k, n):
    return n - (n+k-1)//k


def read(path):
    with path.open(encoding="ascii", newline="") as fp:
        for row in csv.DictReader(fp):
            require(None not in row and None not in row.values(), path)
            k, n = int(row["k"]), int(row["n"])
            yield (k, n), row


def common(pair, row):
    d = degree(*pair)
    require(int(row["D"]) == d, (pair, "degree"))
    require(row["certified"] == ("0" if pair == EXCEPTION else "1"),
            (pair, "certified flag"))
    if pair != EXCEPTION:
        require(1 <= int(row["margin_at_j"]) < d, (pair, "margin index"))


def compare_engine2(paths, floors, wanted):
    remaining = set(wanted)
    for path in paths:
        for pair, row in read(path):
            require(pair in remaining, (path, pair, "duplicate or unexpected pair"))
            remaining.remove(pair)
            common(pair, row)
            lo, hi = Decimal(row["margin_lo"]), Decimal(row["margin_hi"])
            require(lo.is_finite() and hi.is_finite() and lo <= hi, (pair, "interval"))
            if pair == EXCEPTION:
                require(lo <= 0 <= hi, (pair, "expected the interval to contain zero"))
            else:
                require(lo > 0 and floors[pair] <= hi, (pair, "incompatible margins"))
    require(not remaining, f"{len(remaining)} missing pairs")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--fresh", type=Path, help="new engine2 CSV for 3 <= k <= 128 and 2k <= n < 22k")
    fresh = args.parse_args().fresh
    digest = hashlib.sha256((ROOT/"gates/ball.py").read_bytes()).hexdigest()[:16]
    floors = {}
    for name, first, last, a, b in STRIPS:
        previous_count = len(floors)
        for (k, n), row in read(ROOT/"data/machine"/name):
            pair = (k, n)
            require(first <= k <= last and a*k <= n < b*k and pair not in floors, pair)
            common(pair, row)
            require(row["engine_digest"] == digest, (pair, "engine digest"))
            require(int(row["grid_bad"]) == int(pair == EXCEPTION), (pair, "grid_bad"))
            if pair == EXCEPTION:
                require(not row["margin_floor"], (pair, "unexpected floor"))
                floors[pair] = None
            else:
                lower = Decimal(row["margin_floor"])
                require(lower.is_finite() and lower > 0, (pair, "floor"))
                floors[pair] = lower
        require(len(floors) - previous_count == sum((b-a)*k for k in range(first, last+1)), name)
    compare_engine2([ROOT/"data/engine2"/s[0] for s in STRIPS], floors, floors)
    require(len(floors) == 252418 and EXCEPTION in floors, "archive size")
    print("Both archives agree on 252,418 flags. Only (2,4) is uncertified.")
    required = {(k, n) for k in range(3, 129) for n in range(2*k, 22*k)}
    nodes = sum(degree(*p)-1 for p in required)
    require(len(required) == 165060 and nodes == 167433840 and required <= floors.keys(), "required range")
    print(f"Both record positive lower bounds for {len(required):,} required pairs ({nodes:,} grid nodes).")
    old = [p for p, _ in read(ROOT/"arb/out/assumed-6.csv")]
    require(len(old) == len(set(old)) == 9801 and set(old) <= required, "original list")
    print("They include the 9,801 pairs that lean/PROOF-6.md lists as pending.")
    if fresh:
        compare_engine2([fresh], floors, required)
        print("Fresh engine2 output covers the required range and passes the same margin check.")


if __name__ == "__main__":
    main()
