"""The construction of PROOF.md, Section 1 (the same function as `V` in the Lean file)."""


def sgn(r):
    """+1 on even residues, -1 on odd residues."""
    return 1 if r % 2 == 0 else -1


def line(m, k, d):
    """The line value l(d): affine along each residue class modulo m."""
    q, r = divmod(d, m)
    if r == 0:
        return q
    if r % 2 == 1:
        return 4 * k * (r + 1) + 1 - q
    return 4 * k * (m + 1 - r) + 2 + q


def value(m, k, d):
    """v(d) = l(d) + [d = 0] + [d = N-1] - [d = N], with N = 4mk + 1."""
    N = 4 * m * k + 1
    return line(m, k, d) + (d == 0) + (d == N - 1) - (d == N)


def values(m, k):
    """[v(1), ..., v(N)]: the off-diagonal values, a permutation of 1..N."""
    N = 4 * m * k + 1
    return [value(m, k, d) for d in range(1, N + 1)]


def values_by_runs(m, k):
    """The same permutation described by residue runs: classes take consecutive value
    intervals in the order 0, 1, m-1, 3, m-3, ..., m-2, 2 (odd residues decreasing,
    even residues increasing), then the values at distances N-1 and N are exchanged."""
    N = 4 * m * k + 1
    order = [0]
    for r in range(1, m - 1, 2):
        order += [r, m - r]
    v = [0] * (N + 1)
    base = 1
    for r in order:
        ds = [d for d in range(1, N + 1) if d % m == r]
        vals = list(range(base, base + len(ds)))
        if r % 2 == 1:
            vals.reverse()
        for d, x in zip(ds, vals):
            v[d] = x
        base += len(ds)
    v[N - 1], v[N] = v[N], v[N - 1]
    return v[1:]


def matrix(vals):
    """The symmetric Toeplitz matrix with 1 on the diagonal and vals[d-1] on off-diagonal d."""
    h = [1] + list(vals)
    n = len(h)
    return [[h[abs(i - j)] for j in range(n)] for i in range(n)]


def det(M):
    """Exact integer determinant (Bareiss fraction-free elimination)."""
    A = [row[:] for row in M]
    n = len(A)
    sign, prev = 1, 1
    for c in range(n - 1):
        if A[c][c] == 0:
            for r in range(c + 1, n):
                if A[r][c] != 0:
                    A[c], A[r] = A[r], A[c]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(c + 1, n):
            for j in range(c + 1, n):
                A[i][j] = (A[i][j] * A[c][c] - A[i][c] * A[c][j]) // prev
        prev = A[c][c]
    return sign * A[n - 1][n - 1]
