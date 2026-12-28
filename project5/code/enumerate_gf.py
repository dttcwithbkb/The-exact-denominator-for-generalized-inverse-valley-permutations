"""Exact arithmetic for the proof, using the standard library only.

A = 1-2*x, B = 1-x. Polynomials are integer tuples in ascending degree.
The program outputs N = A**(i+1) * B**j * V. The numerator h in (25)
is (-1)**(i+j+1) times N. No polynomial is fitted to data.
"""
import argparse
import json
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb


def trim(c):
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return tuple(c)


def add(f, g, sign=1):
    c = list(f) + [0] * max(0, len(g)-len(f))
    for n, v in enumerate(g):
        c[n] += sign * v
    return trim(c)


def mul(*factors):
    p = (1,)
    for f in factors:
        c = [0] * (len(f)+len(p)-1)
        for u, a in enumerate(p):
            for v, b in enumerate(f):
                c[u+v] += a*b
        p = trim(c)
    return p


def mon(n, c=1):
    return (0,)*n+(c,) if c else (0,)


@cache
def factor(power, rate):
    assert power >= 0
    return tuple(comb(power, v)*(-rate)**v for v in range(power+1))


def A(n):
    return factor(n, 2)


def B(n):
    return factor(n, 1)


def evaluate(f, x):
    y = 0
    for a in reversed(f):
        y = y*x+a
    return y


def series(f, i, j, limit):
    """Division by the conjectured denominator with constant coefficient 1."""
    den = mul(A(i+1), B(j))
    coeff = []
    for n in range(limit+1):
        rhs = f[n] if n < len(f) else 0
        coeff.append(rhs-sum(den[h]*coeff[n-h]
                             for h in range(1, min(n+1, len(den)))))
    return coeff


def append(w, b):
    """Append a letter of relative rank b."""
    return tuple(y+(y >= b) for y in w)+(b,)


def defects(w):
    """Return I, J and individual zero-contribution flags by suffix DP."""
    n = len(w)
    extra = [0]*n
    zero = [False]*n
    i = j = asc = 0
    for s in range(n-1, -1, -1):
        if s+1 < n and w[s] < w[s+1]:
            asc += 1
        greater = 0
        for t in range(s+1, n):
            if w[t] > w[s]:
                greater += 1
                if extra[t]+1 > extra[s]:
                    extra[s] = extra[t]+1
        i += greater-extra[s]
        j += asc-extra[s]
        zero[s] = (extra[s] == greater == asc)
    return i, j, zero


def marked_positions(w, zero):
    least = len(w)+1
    marks = []
    for s, val in enumerate(w):
        if val < least:
            least = val
            if zero[s]:
                marks.append(s)
    return marks


def prefixes(imax, jmax):
    """Yield ALL relevant prefixes within the length bound, even non-reduced ones.

    Non-record ascents (U) consume at least their corank in J. A descent
    of rank b costs b-1 in I. The maximum of a prefix ending with U
    occurs by position imax+jmax. Larger records can be skipped.
    """
    yield (1,), 0, 0, []  # exceptional prefix for a history with no U
    if jmax == 0:
        return
    length_bound = 2*imax+3*jmax

    def visit(w, i, j):
        n = len(w)
        if n >= length_bound or j >= jmax:
            return
        if n+1 <= imax+jmax:
            yield from visit(w+(n+1,), i, j)
        if n+1 < length_bound:
            for b in range(1, min(w[-1], imax-i+1)+1):
                yield from visit(append(w, b), i+b-1, j)
        for d in range(1, min(n-w[-1], jmax-j)+1):
            v = append(w, n+1-d)
            a, h, flags = defects(v)
            assert h-j == a-i+d and a >= i
            if a <= imax and h <= jmax:
                yield v, a, h, marked_positions(v, flags)
                yield from visit(v, a, h)

    yield from visit((1,), 0, 0)


def census(imax, jmax):
    """Count reduced prefixes by size and number of marks, and short prefixes by last rank."""
    cores, short = Counter(), Counter()
    for w, a, j, marks in prefixes(imax, jmax):
        p = len(w)
        if p <= imax-a+j:
            short[a, j, p, w[-1]] += 1
        if any(t == s+1 for s, t in zip(marks, marks[1:])):
            continue
        r = len(marks)
        if j:
            assert r <= j and p-r <= 2*a+2*j
        cores[a, j, p, r] += 1
    return cores, short


@cache
def stable(b, k):
    """A**(k+1) times the tail for length >= k+1 and last rank b.

    Before the first paid descent of cost d, a free gap is empty if
    allowed, or ends in a record. Its generating function times A
    is B if d < b, and x otherwise.
    """
    if k == 0:
        return (1,)
    f = (0,)
    for d in range(1, k+1):
        gap = B(1) if d < b else mon(1)
        f = add(f, mul(mon(1), gap, A(d-1), stable(d+1, k-d)))
    return f


@cache
def tail(p, b, k):
    """A**(k+1) times the exact suffix series, including short initial states."""
    if p >= k+1:
        return stable(b, k)
    f = add(tail(p+1, 1, k), tail(p+1, p+1, k))
    for d in range(1, min(k, b-1)+1):
        f = add(f, mul(A(d), tail(p+1, d+1, k-d)))
    return mul(mon(1), f)


def numerator(i, j, cores, short):
    """Sum disjoint prefix classes and correct the finite initial states."""
    f = (0,)
    leading = Fraction(0)
    most = 0
    for (a, h, p, r), c in cores.items():
        if h != j or a > i:
            continue
        k = i-a
        f = add(f, mul(mon(p, c), B(j-r), A(a), stable(k+1, k)))
        if a == 0:
            leading += Fraction(c, 2**(p-r))
        if a == i and r == j:
            most += c
    for (a, h, p, b), c in short.items():
        k = i-a
        if h != j or a > i or p > k+j:
            continue
        correction = add(tail(p, b, k), stable(k+1, k), -1)
        f = add(f, mul(mon(p, c), B(j), A(a), correction))
    assert len(f)-1 <= 3*i+max(1, 3*j)
    assert evaluate(f, Fraction(1, 2))*2**j == leading/4**i > 0
    if j:
        assert most > 0 and evaluate(f, 1) == (-1)**i * most
    return f


def rows(imax, jmax, upto):
    cores, short = census(imax, jmax)
    results = []
    for i in range(imax+1):
        for j in range(jmax+1):
            f = numerator(i, j, cores, short)
            results.append(dict(i=i, j=j, N=f, h=[(-1)**(i+j+1)*a for a in f],
                                half_limit=str(evaluate(f, Fraction(1, 2))*2**j),
                                one_limit=(-1)**(i+1)*evaluate(f, 1),
                                counts_from_n0=series(f, i, j, upto)))
    return dict(max_i=imax, max_j=jmax, through_n=upto, results=results,
                cores_a_j_p_r_count=[[*u, n] for u, n in sorted(cores.items())],
                short_a_j_p_b_count=[[*u, n] for u, n in sorted(short.items())])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--imax', type=int, default=3)
    parser.add_argument('--jmax', type=int, default=3)
    parser.add_argument('--upto', type=int, default=20)
    args = parser.parse_args()
    if min(args.imax, args.jmax, args.upto) < 0:
        parser.error("bounds must be nonnegative")
    print(json.dumps(rows(args.imax, args.jmax, args.upto), indent=1))
