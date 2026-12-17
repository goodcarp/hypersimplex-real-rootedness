#!/usr/bin/env python3
"""ball.py - rigorous grid signs of h*(Delta_{k,n}) from the root-of-unity formula, in ball arithmetic.

What it proves at a pair it certifies: h* has D = n - ceil(n/k) distinct negative real roots.

How. For x > 0 (x != 1 is not needed: the denominators below never vanish at a negative argument),

    h*(-x) = (1+x)^n * S(x),
    S(x)   = sum_{q=0}^{k-1} (-1)^q binom(n,q) (1/l) sum_{v^l = -x} v^q / (1-v)^n ,      l = k-q.

This is an identity of rational functions. Proof: the Ehrhart polynomial is
E(t) = [z^{kt}] ((1-z^{t+1})/(1-z))^n = sum_q (-1)^q binom(n,q) c_{(k-q)t-q}, c_m = binom(n-1+m, n-1), c_m = 0 for
m < 0 (so q >= k contributes nothing); h*(x) = (1-x)^n sum_t E(t) x^t; and for l >= 1, with f(v) = (1-v)^(-n),
sum_t c_{lt-q} x^t = (1/l) sum_{v^l = x} v^q f(v) (multisection of the series of f, then continuation).

The engine evaluates S at the trigonometric grid point x_j = r_j^k, r_j = sin(j pi/n) / sin(j pi/n + pi/k),
j = 1..D-1, with every operation done on balls (Arb, through python-flint): the result is a ball that contains
the true value. If the ball of S(x_j) lies strictly on the side of sign (-1)^j for every j, then, since
0 > -x_1 > -x_2 > ... (r_j increases with j because j/n + 1/k < 1) and h*(0) = 1 > 0, h* changes sign D-1
times on the negative axis. h* has degree D and positive leading coefficient, so its sign at -infinity is
(-1)^D, opposite to the sign at -x_{D-1}: one more root. D distinct negative roots.

Only two things are borrowed: E(t) as above (the lattice-point count of the dilated hypersimplex), and
deg h* = D with nonnegative coefficients. gates/signs.py borrows the same two.

Domain. The claim is for integers k >= 2 and n >= 2k only (for k > n/2 the degree is not n - ceil(n/k); use the
symmetry k -> n-k). There D >= (n-1)(k-1)/k >= 3/2, so D >= 2 and there is always at least one grid point.
Anything else is refused with ValueError. No check in this file is an assert: the file behaves the same under
python -O (review R-06 showed the first version did not).

Tail rule. For fixed q the l roots v_t = rho e^{i phi_t}, phi_t = pi(2t+1)/l, come in conjugate pairs
(t, l-1-t), and |1 - v_t| increases with t for t <= (l-1)/2. So after pair t, every later root has
|v^q/(1-v)^n| <= rho^q |1-v_t|^(-n). When that bound times the number of roots left is below a threshold the
remaining roots are not evaluated and the bound is added to the radius of the ball. Nothing is dropped.

Precision is raised (128, 256, ... bits) at a point until its ball excludes zero. A point whose ball still
contains zero at the last precision makes the pair UNCERTIFIED. That is not a verdict about the pair.

  ball.py selftest
  ball.py run [N,K ...] [--chain K:N1-N2 ...] [--out FILE] [--jobs J]
  ball.py check FILE [--sample M | --all]
                              every row: domain, degree, digest, method; then replay a sample (or all) without the tail rule
  ball.py bench N,K

A results row counts as done on resume only if it parses, is certified, carries this file's digest and the right D.
Exit 0 ok, 1 a self-test failed, a requested pair is not certified, or a check found a difference.
"""
import argparse, hashlib, json, math, os, random, sys, time
from fractions import Fraction
from flint import arb, acb, ctx, fmpq, fmpz

PRECS = (128, 256, 512, 1024, 2048, 4096, 8192)
_TABLE = {}


def engine_digest():
    return hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()[:16]


def in_domain(n, k):
    return type(n) is int and type(k) is int and k >= 2 and n >= 2 * k


def degree(n, k):
    return n - (-(-n // k))


def binomials(n, k):
    out, b = [], 1
    for q in range(k):
        out.append(b)
        b = b * (n - q) // (q + 1)
    return out


def tables(k):
    """For l = 1..k and t < l//2: (cos phi, sin phi, e^{i q phi}) with phi = pi(2t+1)/l, q = k-l. Depends on the precision."""
    key = (k, ctx.prec)
    if key not in _TABLE:
        if len(_TABLE) > 6:
            _TABLE.clear()
        T = {}
        for l in range(1, k + 1):
            q = k - l
            rows = []
            for t in range(l // 2):
                s, c = arb.sin_cos_pi_fmpq(fmpq(2 * t + 1, l))
                sq, cq = arb.sin_cos_pi_fmpq(fmpq(q * (2 * t + 1), l))
                rows.append((c, s, acb(cq, sq)))
            T[l] = rows
        _TABLE[key] = T
    return _TABLE[key]


def S_over_ref(n, k, logr, bins, tol_bits, stats=None, mutate=None, audit=None):
    """A ball containing S(x)/ref at x = r^k, where logr is a ball containing log r and
    ref = (2/k) |1 - r e^{i pi/k}|^(-n) > 0 is the size of the nearest pair of the q = 0 section.
    tol_bits = None evaluates every root (no tail rule).
    audit: a list that receives, for every use of the tail rule, what was omitted and what was added to the radius.
    mutate: used only by the self-test's negative controls."""
    T = tables(k)
    r = logr.exp()
    c1, s1, _ = T[k][0] if k >= 2 else (arb(-1), arb(0), None)
    d = abs(acb(1 - r * c1, -(r * s1)))
    ref = 2 * (d ** (-n)) / k
    thr = None if tol_bits is None else ref / (arb(2) ** tol_bits) / k
    total = arb(0)
    nterms = 0
    for l in range(k, 0, -1):
        q = k - l
        e = fmpq(k, l)
        rho = (logr * e).exp()
        coef = (logr * (e * q)).exp() * arb(fmpz(bins[q])) / l          # binom(n,q) rho^q / l  > 0
        acc = arb(0)
        cut = False
        rows = T[l]
        for t, (c, s, eq) in enumerate(rows):
            z = acb(1 - rho * c, -(rho * s)) ** (-n)                     # (1 - v_t)^(-n)
            acc += 2 * (eq * z).real                                     # v_t and its conjugate
            nterms += 1
            if thr is not None:
                left = l - 2 * (t + 1)                                   # roots not yet evaluated
                if left == 0:
                    break
                bound = coef * abs(z) * (left - 1 if mutate == "left-1" else left)
                if bound < thr:                                          # certain, or the rule is not used
                    added = bound.upper()
                    total += arb(0, added)
                    if audit is not None:
                        audit.append((l, q, t, rho, coef, added))
                    cut = True
                    break
        if l % 2 == 1 and not cut:                                       # the real root v = -rho
            mid = (1 + rho) ** (-n)
            acc += mid if q % 2 == 0 else -mid
            nterms += 1
        if mutate == "nosign":
            total += coef * acc
        else:
            total += coef * acc if q % 2 == 0 else -(coef * acc)
    if stats is not None:
        stats["terms"] = stats.get("terms", 0) + nterms
    return total / ref


def grid_logr(n, k, j):
    if not (in_domain(n, k) and type(j) is int and 1 <= j and Fraction(j, n) + Fraction(1, k) < 1):
        raise ValueError("grid point outside the range of the claim: n=%r k=%r j=%r" % (n, k, j))
    return (arb.sin_pi_fmpq(fmpq(j, n)) / arb.sin_pi_fmpq(fmpq(j, n) + fmpq(1, k))).log()


def certify(n, k, precs=PRECS, tail=True, expect=None):
    """expect: None for the true pattern (-1)^j; a function j -> +-1 is used only by the negative controls."""
    t0 = time.time()
    if not in_domain(n, k):
        raise ValueError("outside the claim (need integers k >= 2, n >= 2k): n=%r k=%r" % (n, k))
    if not precs:
        raise ValueError("no precision given")
    D = degree(n, k)
    if D < 2:                                                            # cannot happen in the domain; never certify by default
        raise ValueError("D = %d < 2 at n=%r k=%r" % (D, n, k))
    res = {"n": n, "k": k, "D": D, "engine": "ball", "digest": engine_digest()}
    bins = binomials(n, k)
    stats, worst, worst_j, raised, failed = {}, None, None, 0, []
    max_prec = precs[0]
    for j in range(1, D):
        want = (1 if j % 2 == 0 else -1) if expect is None else expect(j)
        ok = False
        for p in precs:
            ctx.prec = p
            m = S_over_ref(n, k, grid_logr(n, k, j), bins, (p // 2) if tail else None, stats) * want
            if m > 0:
                ok = True
                break
            if m < 0:                                                    # certainly the wrong sign: no precision will help
                break
        if p != precs[0]:
            raised += 1
        max_prec = max(max_prec, p)
        if not ok:
            failed.append([j, "wrong sign for certain" if m < 0 else "ball contains zero at %d bits" % p])
            if len(failed) >= 8:
                break
            continue
        lo = math.nextafter(float(m.lower()), -math.inf)                 # reported only; rounded down so it is a lower bound
        if worst is None or lo < worst:
            worst, worst_j = lo, j
    ctx.prec = precs[0]
    res.update(certified=not failed, method="ball-grid" if not failed else "none", grid_bad=len(failed), grid_bad_at=failed,
               min_margin_lower=worst, min_margin_at=worst_j, points_raised=raised, max_prec=max_prec,
               terms=stats.get("terms", 0), seconds=round(time.time() - t0, 2))
    return res


# ---------------------------------------------------------------------------------------------------- self-test

def _exact_hstar(n, k):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import hs
    F, D = hs.build_F(n, k)
    return [hs.horner(p, 1) for p in F], D


def selftest():
    ok = True
    def say(name, good, detail=""):
        nonlocal ok
        ok &= bool(good)
        print("  %-78s %s %s" % (name, "ok" if good else "FAIL", detail))

    # 1. the formula, end to end: the ball of (1+x)^n S(x) contains the exact rational h*(-x), at dyadic x
    ctx.prec = 256
    hits = tot = 0
    mut_hits = mut_tot = 0
    for (n, k) in [(4, 2), (5, 2), (7, 3), (9, 3), (12, 4), (13, 5), (17, 4), (20, 7), (24, 12), (25, 12), (31, 6), (40, 9), (41, 20)]:
        c, D = _exact_hstar(n, k)
        bins = binomials(n, k)
        for num, den in [(1, 8), (3, 4), (5, 4), (9, 2), (37, 1), (1, 1024), (1, 1)]:
            x = Fraction(num, den)
            exact = sum(ci * (-x) ** i for i, ci in enumerate(c))
            logr = (arb(fmpq(num, den)).log()) / k
            T = tables(k)
            c1, s1, _ = T[k][0]
            r = logr.exp()
            ref = 2 * (abs(acb(1 - r * c1, -(r * s1))) ** (-n)) / k
            scale = (1 + arb(fmpq(num, den))) ** n * ref
            for tail in (None, 100):
                val = S_over_ref(n, k, logr, bins, tail) * scale
                tot += 1
                good = val.overlaps(arb(fmpq(exact.numerator, exact.denominator)))
                if tail is None and exact != 0:                           # with every root evaluated the ball is also tight
                    good = good and val.rad() < abs(val.mid()) * 1e-40
                hits += bool(good)
            mut = S_over_ref(n, k, logr, bins, None, mutate="nosign") * scale
            mut_tot += 1
            mut_hits += bool(not mut.overlaps(arb(fmpq(exact.numerator, exact.denominator))))
    say("ball of (1+x)^n S(x) contains exact h*(-x), with and without the tail rule", hits == tot, "%d of %d" % (hits, tot))
    say("control: the formula without (-1)^q misses the exact value", mut_hits == mut_tot, "%d of %d" % (mut_hits, mut_tot))

    # 2. the engine agrees with direct exact evaluation of h* at the grid points (sign from a 400-bit rational neighbour)
    import mpmath as mp
    mp.mp.prec = 400
    agree = pts = 0
    for (n, k) in [(9, 3), (16, 4), (23, 5), (30, 6), (30, 15), (37, 9), (44, 22), (45, 22), (60, 8)]:
        c, D = _exact_hstar(n, k)
        ctx.prec = 128
        bins = binomials(n, k)
        for j in range(1, D):
            m = S_over_ref(n, k, grid_logr(n, k, j), bins, 64)
            xr = (mp.sin(mp.pi * j / n) / mp.sin(mp.pi * j / n + mp.pi / k)) ** k
            v = mp.mpf(0)
            for ci in reversed(c):
                v = v * (-xr) + ci
            pts += 1
            agree += (m > 0 and v > 0) or (m < 0 and v < 0)
    say("sign of the ball equals the sign of h* at every grid point of 9 pairs", agree == pts, "%d of %d" % (agree, pts))

    # 3. pairs certified, and the pair that must not be
    good = all(certify(n, k)["certified"] for (n, k) in [(5, 2), (12, 4), (60, 8), (96, 12), (130, 2), (200, 16), (64, 32), (65, 32), (240, 60)])
    say("nine pairs across the regimes certify", good)
    r = certify(4, 2)
    say("control: (4,2), where h* = (1+x)^2 has a double root on the grid, is NOT certified", not r["certified"], str(r["grid_bad_at"]))
    r = certify(60, 8, expect=lambda j: 1 if j % 2 else -1)
    say("control: the opposite sign pattern is refused (for certain, at the first point)", not r["certified"] and "certain" in r["grid_bad_at"][0][1])
    r = certify(60, 8, expect=lambda j: (1 if j % 2 == 0 else -1) * (-1 if j == 17 else 1))
    say("control: one flipped expectation at j = 17 is caught at j = 17", not r["certified"] and r["grid_bad_at"][0][0] == 17)

    # 4. the tail rule never changes an answer: with and without it the balls overlap, and both exclude zero
    over = tot = 0
    saved = {}
    for (n, k) in [(300, 12), (512, 8), (130, 60), (1024, 16)]:
        ctx.prec = 128
        bins = binomials(n, k)
        D = degree(n, k)
        for j in sorted(set([1, 2, 3, D // 3, D // 2, D - 2, D - 1])):
            sa, sb = {}, {}
            a = S_over_ref(n, k, grid_logr(n, k, j), bins, 64, sa)
            b = S_over_ref(n, k, grid_logr(n, k, j), bins, None, sb)
            tot += 1
            over += a.overlaps(b) and not a.contains(0) and not b.contains(0)
            saved[(n, k)] = saved.get((n, k), 0) + sb["terms"] - sa["terms"]
    say("tail rule: truncated and full balls overlap and exclude zero", over == tot, "%d of %d; terms saved %s" % (over, tot, saved))
    # control for the tail rule: a tail bound that is too small by construction must be detectable as non-overlap
    ctx.prec = 256
    n, k = 40, 9
    bins = binomials(n, k)
    lg = grid_logr(n, k, 3)
    full = S_over_ref(n, k, lg, bins, None)
    T = tables(k)
    crude = arb(0)
    r = lg.exp()
    ref = 2 * (abs(acb(1 - r * T[k][0][0], -(r * T[k][0][1]))) ** (-n)) / k
    for l in range(k, 0, -1):                                           # nearest pair only, no error term: must NOT contain the full value
        q = k - l
        rho = (lg * fmpq(k, l)).exp()
        coef = (lg * (fmpq(k, l) * q)).exp() * arb(fmpz(bins[q])) / l
        if T[l]:
            c, s, eq = T[l][0]
            z = acb(1 - rho * c, -(rho * s)) ** (-n)
            crude += (coef * 2 * (eq * z).real) * (1 if q % 2 == 0 else -1)
    say("control: dropping the tails without adding their bound gives a ball that misses the value", not (crude / ref).overlaps(full))

    # 5. the degree, the domain, and the tail accounting (added after review R-06)
    degs = [(5, 2), (7, 3), (13, 5), (17, 4), (20, 7), (22, 6), (31, 6), (41, 20), (12, 4), (24, 12), (9, 4), (25, 12)]
    say("degree() equals the exact degree of h*, and the leading coefficient is positive",
        all(degree(n, k) == max(i for i, c in enumerate(_exact_hstar(n, k)[0]) if c) and _exact_hstar(n, k)[0][degree(n, k)] > 0 for (n, k) in degs))
    refused = 0
    outside = [(9, 5), (3, 2), (2, 2), (5, 1), (-6, 2), (True, 2), (10.0, 3), (7, 9)]
    for (n, k) in outside:
        try:
            certify(n, k)
        except ValueError:
            refused += 1
    say("control: inputs outside the claim raise ValueError (also under python -O)", refused == len(outside), "%d of %d" % (refused, len(outside)))
    try:
        certify(60, 8, precs=())
        say("control: an empty precision ladder is refused", False)
    except ValueError:
        say("control: an empty precision ladder is refused", True)

    def account(n, k, logr, tol, mutate=None):
        """(cuts, cuts where the omitted roots certainly exceed what was added to the radius)."""
        aud = []
        S_over_ref(n, k, logr, binomials(n, k), tol, mutate=mutate, audit=aud)
        T = tables(k)
        over = 0
        for (l, q, t, rho, coef, added) in aud:
            om = arb(0)
            for t2 in range(t + 1, l // 2):
                c, s, _ = T[l][t2]
                om += 2 * abs(acb(1 - rho * c, -(rho * s)) ** (-n))
            if l % 2 == 1:
                om += (1 + rho) ** (-n)
            over += bool(coef * om > added)
        return len(aud), over
    ctx.prec = 128
    cuts = over = 0
    for (n, k) in [(300, 12), (130, 60), (1024, 16), (65, 32), (700, 31)]:
        D = degree(n, k)
        for j in sorted(set([1, 2, 5, D // 4, D // 2, D - 2, D - 1])):
            a, b = account(n, k, grid_logr(n, k, j), 64)
            cuts += a; over += b
    say("tail accounting: what is added to the radius is never below the omitted roots", cuts > 100 and over == 0, "%d cuts, %d short" % (cuts, over))
    a, b = account(700, 31, arb(-40), 64, mutate="left-1")               # tiny x: all roots of a section have nearly equal size
    a0, b0 = account(700, 31, arb(-40), 64)
    say("control: counting one root too few in the tail is caught by the accounting", b > 0 and b0 == 0 and a0 > 0, "%d of %d cuts short; unmodified %d of %d" % (b, a, b0, a0))

    # 6. agreement with the float scout's margin where the scout is resolved
    try:
        import fast
        mm = fast.margins(512, 8)
        fm = [float(v) for v in mm[1]]                                   # (D, margins, conditioning)
        ctx.prec = 128
        bins = binomials(512, 8)
        worst = 0.0
        for j in (1, 2, 5, 100, 300, 447):
            b = S_over_ref(512, 8, grid_logr(512, 8, j), bins, 64)
            worst = max(worst, abs(float(b.mid()) - fm[j - 1]) / max(1e-300, abs(fm[j - 1])))
        say("margins agree with gates/fast.py at (512,8)", worst < 1e-8, "worst relative difference %.2e" % worst)
    except Exception as ex:                                              # the scout is optional here
        print("  (fast.py comparison skipped: %s)" % ex)
    print("selftest:", "PASS" if ok else "FAIL")
    return ok


# ---------------------------------------------------------------------------------------------------- command line

def _job(p):
    try:
        return certify(*p)
    except Exception as ex:                                              # a crash is not a certificate
        return {"n": p[0], "k": p[1], "certified": False, "method": "error", "error": repr(ex), "engine": "ball", "digest": engine_digest()}


def read_rows(path):
    """Rows of a results file; unparsable lines (a killed run can leave one) are counted, not fatal."""
    rows, junk = [], 0
    for line in open(path):
        try:
            d = json.loads(line)
            d["n"], d["k"]
            rows.append(d)
        except (ValueError, KeyError, TypeError):
            junk += 1
    return rows, junk


def row_ok(d, digest):
    """A row this engine would stand behind without recomputing: in the domain, certified, this digest, the right D."""
    return (in_domain(d.get("n"), d.get("k")) and d.get("certified") is True and d.get("digest") == digest
            and d.get("method") == "ball-grid" and d.get("D") == degree(d["n"], d["k"]) and d.get("grid_bad") == 0)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    r = sub.add_parser("run"); r.add_argument("pairs", nargs="*"); r.add_argument("--chain", nargs="*", default=[])
    r.add_argument("--out", default=None); r.add_argument("--jobs", type=int, default=8)
    ck = sub.add_parser("check"); ck.add_argument("file"); ck.add_argument("--sample", type=int, default=40); ck.add_argument("--all", action="store_true")
    b = sub.add_parser("bench"); b.add_argument("pair")
    a = ap.parse_args()
    if a.cmd == "selftest":
        sys.exit(0 if selftest() else 1)
    if a.cmd == "bench":
        n, k = map(int, a.pair.split(","))
        print(json.dumps(certify(n, k)))
        return
    if a.cmd == "check":
        rows, junk = read_rows(a.file)
        dig = engine_digest()
        last = {}
        for d in rows:                                                   # a later row for the same pair supersedes an earlier one
            last[(d.get("n"), d.get("k"))] = d
        rows = list(last.values())
        form = [(d.get("n"), d.get("k")) for d in rows if d.get("certified") is True and not row_ok(d, dig)]
        unc = [(d.get("n"), d.get("k")) for d in rows if d.get("certified") is not True]
        random.seed(20261209)
        good = [d for d in rows if row_ok(d, dig)]
        pick = good if a.all else random.sample(good, min(a.sample, len(good)))
        bad = 0
        for d in pick:
            try:
                r2 = certify(d["n"], d["k"], tail=False)                 # the replay evaluates every root
                same = r2["certified"] is True and abs(r2["min_margin_lower"] - d["min_margin_lower"]) <= 1e-9 * abs(d["min_margin_lower"]) + 1e-300 and r2["min_margin_at"] == d["min_margin_at"]
            except Exception as ex:
                same = False
            bad += not same
            if not same:
                print("DIFFERS", d["n"], d["k"])
        print("%d pairs (%d unparsable lines); certified rows this engine does not stand behind (digest, degree, method or domain): %d %s; "
              "%d replayed without the tail rule, %d differ; rows not certified: %s" % (len(rows), junk, len(form), form[:6], len(pick), bad, unc[:10] or "none"))
        sys.exit(1 if (bad or form or junk) else 0)
    pairs = [tuple(map(int, p.split(","))) for p in a.pairs]
    for ch in a.chain:
        k, rng = ch.split(":"); lo, hi = rng.split("-")
        pairs += [(n, int(k)) for n in range(int(lo), int(hi) + 1)]
    pairs = sorted(set(pairs))
    outside = [p for p in pairs if not in_domain(*p)]
    if outside:
        sys.exit("refused: %d requested pairs are outside the claim (k >= 2, n >= 2k), first %s" % (len(outside), outside[:5]))
    done, lock = set(), None
    if a.out:
        lock = a.out + ".lock"
        try:
            fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, str(os.getpid()).encode()); os.close(fd)
        except FileExistsError:
            sys.exit("refused: %s exists (another run is writing this file, or a killed run left it; remove it if so)" % lock)
        if os.path.exists(a.out):
            rows, junk = read_rows(a.out)
            dig = engine_digest()
            done = {(d["n"], d["k"]) for d in rows if row_ok(d, dig)}
            stale = len({(d["n"], d["k"]) for d in rows}) - len(done)
            if junk or stale:
                print("resume: %d unparsable lines ignored; %d pairs have only rows this engine does not stand behind and will be recomputed" % (junk, stale), flush=True)
            if junk:                                                     # a partial last line must not swallow the next row
                with open(a.out, "a") as f:
                    f.write("\n")
    todo = [p for p in pairs if p not in done]
    todo.sort(key=lambda p: p[0] * p[1] * p[1])
    out = open(a.out, "a") if a.out else None
    import multiprocessing as mpc
    t0 = time.time(); unc = 0
    with mpc.Pool(a.jobs) as pool:
        for i, res in enumerate(pool.imap_unordered(_job, todo, chunksize=1)):
            unc += not res["certified"]
            line = json.dumps(res, sort_keys=True)
            if out:
                out.write(line + "\n"); out.flush()
            else:
                print(line)
            if not res["certified"]:
                print("UNCERTIFIED", res["n"], res["k"], res.get("grid_bad_at"), res.get("error"), flush=True)
            if (i + 1) % 200 == 0:
                print("%d of %d done, %.0f s, uncertified so far %d" % (i + 1, len(todo), time.time() - t0, unc), flush=True)
    if out:
        out.close()
    if lock:
        os.remove(lock)
    print("%d pairs run, %d already present and verified by form, %d uncertified, %.0f s" % (len(todo), len(pairs) - len(todo), unc, time.time() - t0))
    sys.exit(1 if unc else 0)


if __name__ == "__main__":
    main()
