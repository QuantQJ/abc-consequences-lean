# Numerical checks for "prime-power congruences with loss one".
# (1) Lemma 1 (both directions) on [0, N):  f satisfies (A)  <=>  M_n | Delta^n f(0) for all n,
#     where M_n = lcm(1..n) / prod_{p<=n} p.
# (2) Hankel determinants of f and of its difference sequence agree.
# (3) Sum_{i<=N} log M_i against (2/3) N^{3/2}.
import random, math
from math import comb, gcd
from fractions import Fraction
N = 90
def primes(n): return [p for p in range(2, n+1) if all(p % q for q in range(2, int(p**.5)+1))]
P = primes(N)
def M(n):
    m = 1
    for p in P:
        if p > n: break
        e = 0
        while p**(e+1) <= n: e += 1
        m *= p**max(e-1, 0)
    return m
def satisfiesA(f):
    for p in P:
        k = 2
        while p**k < len(f):
            q = p**k
            for x in range(len(f)-q):
                if (f[x+q]-f[x]) % p**(k-1): return False
            k += 1
    return True
def mahler(f):
    b, row = [], f[:]
    while row:
        b.append(row[0]); row = [row[i+1]-row[i] for i in range(len(row)-1)]
    return b
random.seed(1)
# direction <= : b_n = M_n * random integer  ==>  (A)
ok1 = 0
for t in range(40):
    b = [M(n)*random.randint(-5, 5) for n in range(N)]
    f = [sum(b[j]*comb(n, j) for j in range(n+1)) for n in range(N)]
    assert satisfiesA(f); assert mahler(f) == b; ok1 += 1
# direction => : build (A)-functions greedily value by value, check divisibility of every b_n
ok2 = 0
for t in range(40):
    f = []
    for n in range(N):
        # constraints: f[n] = f[n-q] mod p^(k-1) for q = p^k <= n
        mod, res = 1, 0
        for p in P:
            k = 2
            while p**k <= n:
                m2, r2 = p**(k-1), f[n-p**k] % p**(k-1)
                g = gcd(mod, m2); assert (r2-res) % g == 0
                l = mod//g*m2
                while res % m2 != r2: res += mod
                mod, res = l, res % l
                k += 1
        f.append(res + mod*random.randint(-3, 3))
    assert satisfiesA(f)
    b = mahler(f)
    assert all(b[n] % M(n) == 0 for n in range(N)); ok2 += 1
# a near miss: perturb one b_n by 1 where M_n > 1 -> (A) fails
b = [M(n) for n in range(N)]; b[40] += 1
f = [sum(b[j]*comb(n, j) for j in range(n+1)) for n in range(N)]
assert not satisfiesA(f)
def det(Mx):
    n = len(Mx); A = [[Fraction(x) for x in r] for r in Mx]; d = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None: return 0
        if piv != i: A[i], A[piv] = A[piv], A[i]; d = -d
        d *= A[i][i]
        for r in range(i+1, n):
            c = A[r][i]/A[i][i]
            for j in range(i, n): A[r][j] -= c*A[i][j]
    return d
ok3 = 0
for t in range(10):
    f = [random.randint(-9, 9) for _ in range(25)]; b = mahler(f)
    for n in range(1, 12):
        assert det([[f[i+j] for j in range(n)] for i in range(n)]) == det([[b[i+j] for j in range(n)] for i in range(n)])
    ok3 += 1
print("Lemma 1 (<=) passed on", ok1, "random functions; (=>) on", ok2, "; perturbation fails as expected; Hankel identity on", ok3)
# divisibility of Hankel determinant: M-multiples, check prod_{i<n} M_i | det(b_{i+j})_{i,j<n}  (weaker than proved bound uses i<=n-1)
b = [M(n)*random.randint(1, 9) for n in range(60)]
for n in (5, 10, 20, 28):
    d = det([[b[i+j] for j in range(n)] for i in range(n)]); D = 1
    for i in range(n): D *= M(i)
    assert d.denominator == 1 and d.numerator % D == 0
print("Hankel divisibility by prod M_i passed")
def sieve(n):
    s = bytearray([1])*(n+1); s[0:2] = b'\0\0'
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
X = 10**6; PP = sieve(X); S = 0.0; lm = 0.0; out = {}
# log M_n increases by log p at n = p^k, k>=2
events = sorted((p**k, math.log(p)) for p in PP if p*p <= X for k in range(2, 40) if p**k <= X)
j = 0
for n in range(1, X+1):
    while j < len(events) and events[j][0] == n: lm += events[j][1]; j += 1
    S += lm
    if n in (10**3, 10**4, 10**5, 10**6): out[n] = S/((2/3)*n**1.5)
print("sum_{i<=N} log M_i / ((2/3) N^{3/2}):", {k: round(v, 4) for k, v in out.items()})
