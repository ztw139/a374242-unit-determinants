"""Exact determinants of the family: python3 verify_family.py [max_m] [max_k]

For every odd m in [3, max_m] and k in [1, max_k] this builds the permutation for
n = 4mk + 2, checks that it is a permutation of 1..n-1, that the closed formula and the
residue-run description agree, and computes det T exactly.
"""
import sys
from family import values, values_by_runs, matrix, det

max_m = int(sys.argv[1]) if len(sys.argv) > 1 else 11
max_k = int(sys.argv[2]) if len(sys.argv) > 2 else 3

print("n = 22 (m = 5, k = 1):", ",".join(map(str, values(5, 1))))
ok = True
for m in range(3, max_m + 1, 2):
    for k in range(1, max_k + 1):
        n = 4 * m * k + 2
        v = values(m, k)
        assert sorted(v) == list(range(1, n)), (m, k)
        assert v == values_by_runs(m, k), (m, k)
        d = det(matrix(v))
        ok &= abs(d) == 1
        print(f"m={m:2d} k={k} n={n:4d} det={d}", flush=True)
print("all |det| = 1:", ok)
