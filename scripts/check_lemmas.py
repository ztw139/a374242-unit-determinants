"""Numerical checks of every intermediate statement of PROOF.md:
python3 check_lemmas.py [max_m] [max_k]"""
import sys
from fractions import Fraction
from family import sgn, line, value

max_m = int(sys.argv[1]) if len(sys.argv) > 1 else 13
max_k = int(sys.argv[2]) if len(sys.argv) > 2 else 4


def ind(c):
    return 1 if c else 0


for m in range(3, max_m + 1, 2):
    for k in range(1, max_k + 1):
        N = 4 * m * k + 1
        v = lambda d: value(m, k, d)
        # Lemma 2: line step and pairing
        for d in range(0, N + 2 * m):
            assert line(m, k, d + m) == line(m, k, d) + sgn(d % m)
        for t in range(1, m):
            assert line(m, k, t) == line(m, k, m - t) - sgn(m - t)
        # Lemma 3: stride-m second differences
        for i in range(2 * m, N + 1):
            for j in range(N + 1):
                lhs = v(abs(i - j)) - 2 * v(abs(i - m - j)) + v(abs(i - 2 * m - j))
                a, b = abs(i - j), abs(i - 2 * m - j)
                rhs = (ind(j == i) + ind(j == i - 2 * m) + ind(a == N - 1) - ind(a == N)
                       + ind(b == N - 1) - ind(b == N))
                assert lhs == rhs, (m, k, i, j)
        # Lemma 5: folded coefficients
        for i in range(2 * m):
            for r in range(2 * m):
                A = sum((-1) ** q * v(abs(i - (1 + r + 2 * m * q))) for q in range(2 * k))
                B = (-2 * k * sgn((1 + r + 2 * m - i) % m) + ind(i == 1 + r)
                     + 2 * ind(i == 1 + r + m) - ind(i == 0 and r == 2 * m - 1))
                assert A == B, (m, k, i, r)
print("Lemmas 2, 3, 5 hold for all odd m <=", max_m, "and k <=", max_k)

# Section 6: the 4x4 system has determinant 1 as a polynomial identity in m and k.
# Each entry has degree <= 1 in m and in k, so det has degree <= 4 in each variable and the
# 10 x 6 grid below determines it. (The products adjugate * core have degree <= 3 in m and
# <= 2 in k, so the same grid also proves the adjugate identity.)


def det4(M):
    M = [[Fraction(x) for x in r] for r in M]
    d = Fraction(1)
    for c in range(4):
        p = next((r for r in range(c, 4) if M[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, 4):
            f = M[r][c] / M[c][c]
            for j in range(c, 4):
                M[r][j] -= f * M[c][j]
    return d


def core(m, k):
    c = 4 * k
    return [[1 - c, 1, -c, 0],
            [1 - c * (2 - m), c * (m - 1), 0, -(c + 1)],
            [(1 - c) * (2 - m) + 2, -(1 - c) * (m - 1), 1, -c],
            [-2 * k * (3 - 2 * m), 2 * k * (m - 1), 2 * k * (m - 1), -2 * k - 1]]


def adjugate(m, k):
    return [[4*k - 6*m*k + 2*m*m*k, 1 + 6*k - 4*m*k, -2*k + 2*m*k, -1 - 8*k + 4*m*k],
            [1 - 8*k + 10*m*k - 2*m*m*k, -1 - 14*k + 4*m*k, 6*k - 2*m*k, 1 + 16*k - 4*m*k],
            [-1 - 4*k + m + 6*m*k - 2*m*m*k, -3 - 6*k + 4*m*k, 1 + 2*k - 2*m*k, 3 + 8*k - 4*m*k],
            [-2*m*k + 2*m*m*k, 2*k - 4*m*k, -2*k + 2*m*k, -1 + 4*m*k]]


assert all(det4(core(m, k)) == 1 for m in range(-4, 6) for k in range(-2, 4))
for m in range(-4, 6):
    for k in range(-2, 4):
        C, B = core(m, k), adjugate(m, k)
        for a in range(4):
            for b in range(4):
                assert sum(B[a][e] * C[e][b] for e in range(4)) == ind(a == b)
print("4x4 core: det = 1 identically, and the adjugate used in the Lean proof inverts it")
