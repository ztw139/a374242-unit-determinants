"""Negative search at n = 18 (= 2^4 + 2): python3 search_n18.py <stride m>

Tries every residue-fold permutation with stride m (every order of the residue classes,
every direction inside each class) with no swap or one transposition of two values, and
reports those with |det| = 1. With m = 3 (6,576 candidates) and m = 5 (526,080 candidates)
it finds none.
"""
import itertools
import sys
from family import matrix, det

P = 1000000007


def detmod(M, p=P):
    n = len(M)
    A = [[x % p for x in r] for r in M]
    d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c]), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d = d * A[c][c] % p
        inv = pow(A[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = A[r][c] * inv % p
            if f:
                for j in range(c, n):
                    A[r][j] = (A[r][j] - f * A[c][j]) % p
    return d % p


n, m = 18, int(sys.argv[1])
N = n - 1
classes = [[d for d in range(1, N + 1) if d % m == r] for r in range(m)]
pairs = [None] + list(itertools.combinations(range(1, N + 1), 2))
tried = found = 0
for order in itertools.permutations(range(m)):
    for dirs in itertools.product([0, 1], repeat=m):
        V = [0] * (N + 1)
        val = 1
        for r in order:
            for d in (classes[r] if dirs[r] == 0 else classes[r][::-1]):
                V[d] = val
                val += 1
        for pr in pairs:
            W = V[:]
            if pr:
                a, b = pr
                W[a], W[b] = W[b], W[a]
            tried += 1
            M = matrix(W[1:])
            if detmod(M) in (1, P - 1) and abs(det(M)) == 1:
                found += 1
                print("unit:", W[1:], flush=True)
print(f"n={n} stride={m}: {tried} candidates, {found} with |det| = 1")
