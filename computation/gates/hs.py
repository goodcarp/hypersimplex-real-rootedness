#!/usr/bin/env python3
"""Exact h*-numerators from integer counts. Used by the self-test of ball.py.

  E(t;y)  = [z^(kt)] ((1 - y z^(t+1)) / (1 - z))^n
  F(y,x)  = (1-x)^n * sum_t E(t;y) x^t        polynomial, x-degree D = n - ceil(n/k)
  F(1,x)  = h*(Delta_{k,n}, x)

This file shares no code with the sign programs. Standard library only.
"""
from math import comb


# ---------- construction ----------
def E_poly(n, k, t):
    """Coefficients in y (index q) of E(t;y). Zero once (k-q)t - q < 0."""
    out = []
    for q in range(0, k):
        top = (k - q) * t - q
        out.append((-1) ** q * comb(n, q) * comb(top + n - 1, n - 1) if top >= 0 else 0)
    return out


def build_F(n, k):
    """F as a list over i = 0..D of polynomials in y (lists of k ints)."""
    m = -(-n // k)
    D = n - m
    Es = [E_poly(n, k, t) for t in range(0, D + 3)]
    rows = []
    for i in range(0, D + 3):
        row = [0] * k
        for t in range(0, i + 1):
            s = (-1) ** (i - t) * comb(n, i - t)
            if s:
                e = Es[t]
                for q in range(k):
                    row[q] += s * e[q]
        rows.append(row)
    if not all(v == 0 for r in rows[D + 1:] for v in r): raise ArithmeticError("x-degree exceeds D")
    if rows[0] != [1] + [0] * (k - 1): raise ArithmeticError("F(y,0) != 1")
    return rows[:D + 1], D


def horner(poly, y):
    v = 0
    for c in reversed(poly):
        v = v * y + c
    return v
