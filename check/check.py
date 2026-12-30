"""Tests for the paper "Sharp leading exponents for sums of dilates".  Python 3 only.

Entropies are in double precision (tolerance 1e-9), sets are counted exactly.
Random laws live on Z/n, whose torsion the proofs have to cope with.
"""
import itertools, math, random
from collections import defaultdict
from fractions import Fraction

random.seed(20261228)
EPS = 1e-9
log = math.log

def norm(w):
    s = sum(w.values()); return {x: p / s for x, p in w.items() if p > 0}
def rand_law(n):
    return norm({x: random.random() ** random.choice([1, 4, 12]) for x in random.sample(range(n), random.randint(1, n))})
def H(P): return -sum(p * log(p) for p in P.values() if p > 0)
def push(P, f):
    Q = defaultdict(float)
    for x, p in P.items(): Q[f(x)] += p
    return dict(Q)
def comb(n, *terms):
    """law of the sum of independent a*X over the pairs (a, law of X), in Z/n"""
    S = {0: 1.0}
    for a, P in terms:
        T = defaultdict(float)
        for s, p in S.items():
            for x, q in P.items(): T[(s + a * x) % n] += p * q
        S = T
    return dict(S)
def prod(*laws):
    out = {(): 1.0}
    for L in laws: out = {k + (x,): p * q for k, p in out.items() for x, q in L.items()}
    return out
def d(n, P, Q): return H(comb(n, (1, P), (-1, Q))) - (H(P) + H(Q)) / 2
worst = defaultdict(lambda: float("inf"))
def ge(name, big, small):
    worst[name] = min(worst[name], big - small)
    assert big - small > -EPS, (name, big, small)

# 1. The entropy inequalities of Section 2
for _ in range(1500):
    n = random.randint(2, 9); X, Y, W, V = (rand_law(n) for _ in range(4)); a, b = random.randint(-4, 4), random.randint(-4, 4)
    ge("diminishing gain", H(comb(n, (1, X), (1, W))) - H(X), H(comb(n, (1, X), (1, Y), (1, W))) - H(comb(n, (1, X), (1, Y))))
    J = norm({(x, y): random.random() ** 8 for x in range(n) for y in range(n)})       # any joint law of (U, V)
    U, U2 = push(J, lambda z: z[0]), push(J, lambda z: z[1])
    ge("relay", H(comb(n, (1, U), (b, W))) + H(comb(n, (1, U2), (1, W))), H(push(J, lambda z: (z[0] - b * z[1]) % n)) + H(W))
    ge("shared coefficient", H(comb(n, (1, X), (a, W))) - H(X) + H(comb(n, (1, Y), (b, W))) - H(Y),
       H(comb(n, (1, X), (1, Y), (a + b, W))) - H(comb(n, (1, X), (1, Y))))
    ge("triangle", d(n, X, Y) + d(n, Y, W), d(n, X, W))
    ge("sum and difference", (H(X) + H(Y)) / 2 + 3 * d(n, X, Y), H(comb(n, (1, X), (1, Y))))
    ge("H(Z) <= M + 5d", (H(X) + H(Y)) / 2 + 5 * d(n, X, Y), H(comb(n, (1, X), (1, Y), (-1, X), (-1, Y))))
    S = comb(n, (1, X), (-1, X)); t = random.randint(1, 3); B = 2 ** t
    ge("Hadamard", 2 * H(comb(n, *[(1, S)] * (B + 1))), H(comb(n, (1, S), (-B, S))) + H(S))

# 2. The splitting inequalities of Section 3, on four columns with coefficients 1,1,u,u
def given(J, f, g):
    out = defaultdict(lambda: defaultdict(float))
    for z, p in J.items(): out[f(z)][g(z)] += p
    return {u: (sum(L.values()), norm(L)) for u, L in out.items()}
for _ in range(60):
    n = random.randint(2, 3); P, Q, A = (rand_law(n) for _ in range(3)); u = random.randint(-2, 2); c = (1, 1, u, u); a = random.randint(-3, 3)
    lin = lambda z: sum(k * x for k, x in zip(c, z)) % n
    X, T = prod(P, Q, P, Q), prod(A, A, A, A)
    PU, AU = given(X, lin, lambda z: z[1:]), given(T, lin, lambda z: z[1:])
    lhs = tgt = 0.0
    for q, L in PU.values():
        for r, K in AU.values():
            D = defaultdict(float); E = defaultdict(float)
            for x, p in L.items():
                for y, s in K.items():
                    D[tuple((i - j) % n for i, j in zip(x, y))] += p * s; E[tuple((i + a * j) % n for i, j in zip(x, y))] += p * s
            lhs += q * r * (H(D) - (H(L) + H(K)) / 2); tgt += q * r * (H(E) - H(L))
    U, UA = push(X, lin), push(T, lin)
    ge("conditional distance", 2 * d(n, P, A) + 2 * d(n, Q, A) - d(n, U, UA), lhs)
    full = sum(H(comb(n, (1, R), (a, A))) - H(R) for R in (Q, P, Q))
    ge("conditional target", tgt, full - (H(UA) - H(A)))
for _ in range(300):                      # the same with an arbitrary joint law of the two rows
    n = 2; c = (1, 1, 1); J = norm({z: random.random() ** 6 for z in itertools.product(range(n), repeat=6)})
    lin = lambda z: sum(z) % n
    diff = push(J, lambda z: tuple((z[i] - z[i + 3]) % n for i in range(3)))
    cond = given(J, lambda z: (lin(z[:3]), lin(z[3:])), lambda z: tuple((z[i] - z[i + 3]) % n for i in (1, 2)))
    ge("coupled rows", sum(H(push(diff, lambda z, i=i: z[i])) for i in range(3)),
       H(push(J, lambda z: (lin(z[:3]) - lin(z[3:])) % n)) + sum(q * H(L) for q, L in cond.values()))

# 3. From inequality (10) to the constants of Theorem 4 (C is the largest value the inequality allows)
def clog(k): return (k - 1).bit_length()
def allowed(k, r, c, t):
    u, s = clog(k), -(-r // t)
    def ok(C):
        e = k / C; ex = log(1 + 24 * e) + (u + 3 * t + 1) * log(1 + e)
        return ex > 300 or C <= 5 + (u + 2 * t + 1 + s * (c * t + c + 1)) * math.exp(ex)
    lo, hi = 1e-9, 1.0
    while ok(hi): hi *= 2
    for _ in range(80):
        m = (lo + hi) / 2; lo, hi = (m, hi) if ok(m) else (lo, m)
    return lo
for k in [1, 2, 3, 4, 5, 8, 9, 16, 33, 100, 1000, 10 ** 5]:
    for r in [1, 2, 3, 5, 10, 31, 100, 1000, 10 ** 4, 10 ** 6]:
        u = clog(k)
        for c in (1, 2):
            t = int(math.isqrt(r // k)) + 1
            ge("Theorem 4, sharp", c * r + 13 * math.sqrt(k * r) + (69 + 3 * u) * k, allowed(k, r, c, t))
        C = allowed(k, r, 1, 1)
        for x in (.05, .2, .5, 1, 1.5, 2, 3, 5): ge("Theorem 4, near-linear", 30 * k + k * u / x + (3 * u + 18 * r) * math.exp(x), C)

# 4. Sets: exact counts against the bounds and the lower examples
def dil(co, sets): 
    S = {0}
    for a, A in zip(co, sets): S = {s + a * x for s in S for x in A}
    return S
for H0 in range(2, 41):
    A = range(H0); assert len(dil((1, 1), (A, A))) == 2 * H0 - 1
    for a in range(-H0, H0 + 1):
        for b in (H0, -H0):
            if math.gcd(a, b) == 1: assert len(dil((a, b), (A, A))) == H0 ** 2 and len(dil((b, a), (A, A))) == H0 ** 2
    assert log(H0) / log(Fraction(2 * H0 - 1, H0)) > math.log2(H0)
for n in (4, 5, 6):                       # n independent directions, k distinct coefficients
    A = [40 ** i for i in range(n)]
    for k in (2, 3): assert len(dil(range(1, k + 1), [A] * k)) >= math.comb(n, k) and len(dil((1, 1), (A, A))) == n * (n + 1) // 2
for _ in range(400):                      # the trivial consistency test: observed exponents stay below the bound
    A, B = (random.sample(range(random.choice([8, 30])), random.randint(1, 6)) for _ in range(2)); r = random.randint(1, 5)
    a, b = (random.randint(-2 ** r + 1, 2 ** r - 1) for _ in range(2)); N = math.sqrt(len(A) * len(B)); K = len(dil((1, 1), (A, B))) / N
    ge("two sets", log(N) + (r + 13 * math.sqrt(2 * r) + 158) * log(K), log(len(dil((a, b), (A, B)))))

# 5. The independent lower bound: H(S_2n) <= log N + n log 2 + 0.18
def conv(P, Q):
    R = [0.0] * (len(P) + len(Q) - 1)
    for i, p in enumerate(P):
        for j, q in enumerate(Q): R[i + j] += p * q
    return R
for N in (1, 2, 3, 7, 12):
    P = [1 / N] * N
    for i in range(1, 7):
        P = conv(P, P) if len(P) < 900 else P
        if i % 2 == 0 and len(P) == 2 ** i * (N - 1) + 1:
            ge("entropy of S_2n", log(N) + i / 2 * log(2) + .18, -sum(p * log(p) for p in P if p > 0))

# 6. The signed endpoint. Include torsion, K = 1, zeros and repeated terms.
for k in (1, 2, 3, 4, 8, 9):
    u, b = clog(k), 2 ** k
    assert k <= 2 ** u and (k == 1 or 2 ** (u - 1) < k)
    for w in ([b] * k, [-b] * k, [0] * k, [(-1) ** i * b for i in range(k)]):
        assert max(map(abs, w)) <= b < 2 ** (k + 1)
        for n, A in [(6, {0, 2, 4}), (8, {1}), (7, {1, 3, 5}), (8, {0, 1, 3})]:
            S = {0}
            for a in w:
                S = {(y + a * z) % n for y in S for z in A}
            K = Fraction(len({(x + y) % n for x in A for y in A}), len(A))
            if K == 1:
                assert len(S) <= len(A)
            E = 37 * k + k * u + (3 * u + 18 * (k + 1)) * math.e
            ge("signed endpoints", log(len(A)) + E * log(K), log(len(S)))
for u in (3, 4, 8, 32, 100, 1000):
    x = log(u) - 2 * log(log(u))
    assert x > 0 and math.isclose(math.exp(x), u / log(u) ** 2, rel_tol=1e-13)

for name in worst: print(f"{name:28s} smallest slack {max(worst[name], 0):.6f}")
print("all tests passed")
