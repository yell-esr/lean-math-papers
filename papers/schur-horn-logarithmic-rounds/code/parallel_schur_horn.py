"""Constructive version of the theorems (exact rationals for T-transforms, floats for matrices).
usage: python3 parallel_schur_horn.py SEED"""
import sys, random, math
from fractions import Fraction as Fr
import numpy as np

def split(f, y, k):
    """f: list of values whose partial sums dominate those of the decreasing list y (same total).
    Returns (order, a, b, delta): f[order] after moving delta from a (<k) to b (>=k) splits at k."""
    n = len(f); o = list(range(n)); steps = 0
    while True:
        P = [Fr(0)]
        for i in range(n): P.append(P[-1] + f[o[i]] - y[i])
        assert all(p >= 0 for p in P) and P[n] == 0
        d = P[k]
        if d == 0: return o, 0, k, Fr(0), steps
        a = max(r for r in range(k+1) if P[r] < d)
        b = min(r for r in range(k, n+1) if P[r] < d) - 1
        gap = f[o[a]] - f[o[b]]
        assert gap > 0
        if d <= gap: return o, a, b, d, steps
        o[a], o[b] = o[b], o[a]; steps += 1

def solve(pos, f, y, rounds, r):
    """pos: positions (target labels, y decreasing along pos); f: list of (value) free to be ordered.
    Appends transfers (round, p, q, delta) and returns the starting value for each position (as a list)."""
    n = len(pos)
    if n == 1:
        assert f[0] == y[0]; return [f[0]]
    k = (n + 1)//2
    o, a, b, d, s = split(f, y, k)
    g = [f[i] for i in o]; g[a] -= d; g[b] += d
    # recurse; the halves may reorder their entries, so keep identities
    A, permA = solve2(pos[:k], g[:k], y[:k], rounds, r+1)
    B, permB = solve2(pos[k:], g[k:], y[k:], rounds, r+1)
    start = [None]*n
    for j in range(k): start[j] = f[o[permA[j]]]
    for j in range(n-k): start[k+j] = f[o[k+permB[j]]]
    pa = pos[permA.index(a)]; pb = pos[k+permB.index(b-k)]
    if d != 0: rounds.append((r, pa, pb, d))
    return start, [o[permA[j]] for j in range(k)] + [o[k+permB[j]] for j in range(n-k)]

def solve2(pos, f, y, rounds, r):
    if len(pos) == 1:
        assert f[0] == y[0]; return [f[0]], [0]
    return solve(pos, f, y, rounds, r)

def reach(x, y):
    """y majorized by x. returns start (rearrangement of x, by position) and the list of transfers."""
    pos = sorted(range(len(y)), key=lambda i: -y[i])
    rounds = []
    st, perm = solve2(pos, sorted(x, reverse=True), [y[i] for i in pos], rounds, 0)
    start = [None]*len(x)
    for p, v in zip(pos, st): start[p] = v
    return start, sorted(rounds, key=lambda t: t[0])

def check(x, y):
    n = len(x); start, tr = reach(x, y)
    assert sorted(start) == sorted(x)
    z = list(start); cur = -1; used = set()
    for r, p, q, d in tr:
        if r != cur: cur = r; used = set()
        assert p not in used and q not in used; used |= {p, q}
        assert 0 <= d <= z[p] - z[q]
        z[p] -= d; z[q] += d
    assert z == list(y)
    L = math.ceil(math.log2(n)) if n > 1 else 0
    assert all(r < L for r, *_ in tr) and len(tr) <= n-1
    return start, tr

def randpair(n, rng, big=20):
    x = [Fr(rng.randint(-big, big)) for _ in range(n)]
    y = list(x)
    for _ in range(rng.randint(0, 3*n)):
        i, j = rng.sample(range(n), 2); w = Fr(rng.randint(0, 6), 6)
        y[i], y[j] = w*y[i]+(1-w)*y[j], (1-w)*y[i]+w*y[j]
    return x, y

def rotate(A, p, q, target):
    """plane rotation making A[p,p] = target (between A[p,p] and A[q,q])"""
    a, b, h = A[p,p].real, A[q,q].real, (A[p,q]+A[q,p]).real
    f = lambda u: (a*(1-u*u)**2 + 2*u*(1-u*u)*h + 4*u*u*b)/(1+u*u)**2 - target
    lo, hi = 0., 1.; s = f(lo) if abs(f(lo)) > 0 else 1e-300
    for _ in range(200):
        m = (lo+hi)/2
        if f(m)*s > 0: lo = m
        else: hi = m
    u = hi if abs(f(hi)) < abs(f(lo)) else lo
    c, s = (1-u*u)/(1+u*u), 2*u/(1+u*u)
    Q = np.eye(len(A)); Q[p,p]=Q[q,q]=c; Q[p,q]=s; Q[q,p]=-s
    return Q

if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = random.Random(seed); cnt = 0; ma = 0
    for n in list(range(2, 18)) + [31, 32, 33, 64, 65, 100]:
        for _ in range(300 if n < 18 else 20):
            x, y = randpair(n, rng, rng.choice([1, 2, 5, 20])); rng.shuffle(y); check(x, y); cnt += 1
    print("T-transforms, exact arithmetic:", cnt, "pairs, all within ceil(log2 n) rounds and n-1 transforms")
    nrng = np.random.default_rng(seed); worst = 0; cnt = 0
    for n in list(range(2, 14)) + [32, 33, 50]:
        for _ in range(20):
            # Schur-Horn: spectrum l, diagonal d
            x, y = randpair(n, rng); start, tr = check(x, y)
            A = np.diag([float(v) for v in start]); z = [float(v) for v in start]
            for r, p, q, d in tr:
                z[p] -= float(d); z[q] += float(d)
                Q = rotate(A, p, q, z[p]); A = Q@A@Q.T
            worst = max(worst, np.abs(np.diag(A)-np.array([float(v) for v in y])).max(),
                        np.abs(np.linalg.eigvalsh(A)-np.sort([float(v) for v in x])).max())
            # constant diagonal of a full complex Hermitian and of a real non-symmetric matrix, no rearrangement
            for kind in (0, 1):
                M = nrng.normal(size=(n, n)) + (1j*nrng.normal(size=(n, n)) if kind == 0 else 0)
                if kind == 0: M = M + M.conj().T
                xs = [Fr(float(M[i,i].real)) for i in range(n)]; c = sum(xs)/n
                start, tr = check(xs, [c]*n)
                # relabel positions so that the start is xs itself
                left = list(range(n)); m = {}
                for p, v in enumerate(start):
                    i = next(i for i in left if xs[i] == v); left.remove(i); m[p] = i
                zz = [float(v) for v in xs]
                for r, p, q, d in tr:
                    p, q = m[p], m[q]; zz[p] -= float(d); zz[q] += float(d)
                    Q = rotate(M, p, q, zz[p]); M = Q@M@Q.T
                worst = max(worst, np.abs(np.diag(M)-float(c)).max()); cnt += 1
    print("matrices:", cnt, "constant-diagonal cases plus as many/2 Schur-Horn cases, largest error %.1e" % worst)
