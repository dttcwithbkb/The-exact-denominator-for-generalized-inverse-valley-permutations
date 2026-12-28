"""Independent finite diagnostics. No data in this file is a proof hypothesis."""
from bisect import bisect_left
from collections import Counter
from itertools import permutations
from math import factorial
import json
from pathlib import Path
from enumerate_gf import (append, census, defects, marked_positions, numerator,
                          series, tail, stable, evaluate)
from fractions import Fraction


def direct(w):
    """Use original definitions. For each starting value, patience-sort
    the later values larger than it. This uses no insertion or compression."""
    n = len(w)
    inv = maj = raj = 0
    for s, v in enumerate(w):
        if s+1 < n and v > w[s+1]:
            maj += s+1
        ends = []
        for y in w[s+1:]:
            if y < v:
                inv += 1
            else:
                pos = bisect_left(ends, y)
                if pos == len(ends):
                    ends.append(y)
                else:
                    ends[pos] = y
        raj += n-1-s-len(ends)
    return raj-inv, raj-maj


def standardize(w):
    return tuple(sorted(w).index(v)+1 for v in w)


def clone(w, s):
    t = w[s]
    u = tuple(y+(y > t) for y in w)
    return u[:s]+(t+1,)+u[s:]


def check_prefix(w, i, j):
    flags = defects(w)[2]
    marks = marked_positions(w, flags)
    runs = []
    for s in marks:
        if runs and s == runs[-1][-1]+1:
            runs[-1].append(s)
        else:
            runs.append([s])
    assert len(runs) <= j
    skip = {s for run in runs for s in run[1:]}
    u = standardize([v for s, v in enumerate(w) if s not in skip])
    assert len(u)-len(runs) <= 2*i+2*j
    assert direct(u) == (i, j)
    q = marked_positions(u, defects(u)[2])
    assert len(runs) == len(q)
    assert all(b > a+1 for a, b in zip(q, q[1:]))
    for s, run in reversed(list(zip(q, runs))):
        for _ in run[1:]:
            u = clone(u, s)
    assert u == w
    for s in marks:
        expanded = clone(w, s)
        assert direct(expanded) == (i, j)
        assert expanded[-2] < expanded[-1] < len(expanded)
    return not skip, len(runs)


def first_pole_check(i, j):
    """Compute the positive integer -lim (1-x)^j V at 1, for j>=1,
    by the partition formula, independently of the prefix census."""
    # g[t] = sum_{w in S_t with J=0} z^I, as a list of counts.
    g = []
    for t in range(i+1):
        count = Counter()
        for w in permutations(range(1, t+1)):
            a, b = direct(w)
            if b == 0:
                count[a] += 1
        g.append(count)
    def distribute(c, bound):
        # Multiply by prod_{b=1}^bound (1-z^b)^(-1) through degree i.
        for b in range(1, bound+1):
            for a in range(b, i+1):
                c[a] += c[a-b]
        return c
    h = Counter()
    for t in range(i+1):
        h += distribute(Counter({a+t: c for a, c in g[t].items()}), t)
    for _ in range(j-1):
        distribute(h, i)
    return h[i]


def verify():
    path = Path(__file__).resolve().parents[1]/"data"/"functions.json"
    data = json.loads(path.read_text())
    imax, jmax = data["max_i"], data["max_j"]
    cores = Counter({tuple(u[:-1]): u[-1] for u in data["cores_a_j_p_r_count"]})
    short = Counter({tuple(u[:-1]): u[-1] for u in data["short_a_j_p_b_count"]})
    small_cores, small_short = census(2, 2)
    generated = {}
    for row in data["results"]:
        i, j = row["i"], row["j"]
        f = numerator(i, j, cores, short)
        assert list(f) == row["N"]
        assert [(-1)**(i+j+1)*a for a in f] == row["h"]
        assert series(f, i, j, data["through_n"]) == row["counts_from_n0"]
        assert str(evaluate(f, Fraction(1, 2))*2**j) == row["half_limit"]
        assert (-1)**(i+1)*evaluate(f, 1) == row["one_limit"]
        if i <= 2 and j <= 2:
            assert f == numerator(i, j, small_cores, small_short)
        if j > 0:
            assert -row["one_limit"] == first_pole_check(i, j)
        generated[i, j] = row["counts_from_n0"]
    assert len(generated) == (imax+1)*(jmax+1)
    for k in range(8):
        for p in range(1, 11):
            for b in range(1, p+1):
                f = tail(p, b, k)
                assert len(f)-1 <= 2*k+max(0, k+1-p)
                assert evaluate(f, Fraction(1, 2)) == Fraction(1, 4**k)
        if k:
            assert evaluate(stable(k+1, k), 1) == 0
    small_census = Counter()
    small_shortcuts = Counter()
    hist = {}
    tests = Counter()
    for n in range(1, 10):
        counts = Counter()
        for w in permutations(range(1, n+1)):
            i, j = direct(w)
            counts[i, j] += 1
            tests['permutations'] += 1
            if n <= 8:
                a, b, flags = defects(w)
                assert (a, b) == (i, j)
                for s, v in enumerate(w):
                    tops = [w[t] for t in range(s+1, n) if w[t-1] < w[t]]
                    bigger = [y for y in w[s+1:] if y > v]
                    assert flags[s] == (tops == bigger and tops == sorted(tops))
                    tests['position_tests'] += 1
                for rank in range(1, n+2):
                    p, q = direct(append(w, rank))
                    if rank <= w[-1]:
                        assert (p-i, q-j) == (rank-1, 0)
                    elif rank == n+1:
                        assert (p, q) == (i, j)
                    else:
                        assert p >= i and q-j == p-i+n+1-rank
                    tests['append_tests'] += 1
                if n > 1 and w[-2] < w[-1] < n:
                    tests['prefix_tests'] += 1
                    reduced, r = check_prefix(w, i, j)
                    if i <= imax and j <= jmax:
                        if reduced:
                            small_census[i, j, n, r] += 1
                        if n <= imax-i+j:
                            small_shortcuts[i, j, n, w[-1]] += 1
        assert sum(counts.values()) == factorial(n)
        for (i, j), coeff in generated.items():
            assert counts[i, j] == coeff[n], (i, j, n, coeff[n], counts[i, j])
            tests['coefficient_tests'] += 1
        hist[n] = [[i, j, c] for (i, j), c in sorted(counts.items())]
    assert small_census == {u: c for u, c in cores.items() if u[1] and u[2] <= 8}
    assert small_shortcuts == {u: c for u, c in short.items() if u[1] and u[2] <= 8}
    return dict(tests=tests, histograms_n_to_i_j_count=hist)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions execute.")
    print(json.dumps(verify(), indent=1))
