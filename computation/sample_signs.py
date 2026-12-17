"""Recompute random pairs of the sign table with the Rust program.

    python3 sample_signs.py COUNT [--seed SEED]

Pairs are drawn from the 165,060 that the proof uses. For each one the
program encloses every sign again. The result must be certified and equal
the stored row in degree, margin and position of the margin.
"""
import argparse
import csv
import random
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FIELDS = ("k", "n", "D", "certified", "margin_lo", "margin_hi", "margin_at_j")
CRATE = ROOT / "verifier" / "engine2"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("count", type=int)
    parser.add_argument("--seed", type=int, default=random.SystemRandom().randrange(10**9))
    args = parser.parse_args()
    stored = {}
    for path in sorted((ROOT / "data" / "engine2").glob("*.csv")):
        with path.open(encoding="ascii", newline="") as fp:
            for row in csv.DictReader(fp):
                k, n = int(row["k"]), int(row["n"])
                if 3 <= k <= 128 and 2*k <= n < 22*k:
                    stored[k, n] = tuple(row[name] for name in FIELDS)
    if len(stored) != 165060:
        raise SystemExit(f"expected 165,060 stored pairs, found {len(stored):,}")
    draw = sorted(random.Random(args.seed).sample(sorted(stored), args.count))
    cargo = ["cargo", "run", "--quiet", "--offline", "--release",
             "--manifest-path", str(CRATE / "Cargo.toml"), "--", "pair"]
    signs = 0
    for k, n in draw:
        out = subprocess.run(cargo + [str(k), str(n)], check=True, text=True,
                             stdout=subprocess.PIPE).stdout.splitlines()
        fresh = tuple(out[-1].split(",")[:len(FIELDS)])
        if fresh != stored[k, n] or fresh[3] != "1":
            raise SystemExit(f"({k},{n}) differs\n  stored {stored[k, n]}\n  fresh  {fresh}")
        signs += int(fresh[2]) - 1
    print(f"{len(draw)} pairs, {signs:,} signs recomputed. All equal the stored rows. Seed {args.seed}")


if __name__ == "__main__":
    main()
