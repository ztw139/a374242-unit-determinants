# Proof: unit determinants in dimensions n = 4mk + 2 (m odd)

This is the proof that the Lean file `lean/A374242Unit.lean` formalizes, step by step. The table at
the end maps each lemma to its Lean name. `scripts/check_lemmas.py` checks every displayed
identity numerically.

## Statement

For n ≥ 3, OEIS [A374242](https://oeis.org/A374242) defines a(n) as the least nonzero |det T|.
Here T ranges over the n × n symmetric Toeplitz matrices with 1 on the main diagonal and the
values 1, …, n−1 on the n−1 off-diagonals, one value per off-diagonal. Equivalently,
T = (v(|i−j|)) with v(0) = 1 and v a bijection {1, …, n−1} → {1, …, n−1}.
OEIS conjectures that every a(n) is odd.

**Theorem.** Let m ≥ 3 be odd, let k ≥ 1, and put n = 4mk + 2. The bijection v of Section 1
gives det T = ±1. Numerically the sign is always −1.

**Corollary.** a(n) = 1 for every n ≡ 2 (mod 4) with n ≥ 3, except possibly n = 2^a + 2.

*Proof of the corollary.* Write n − 2 = 4j with j ≥ 1, and j = 2^s·m' with m' odd. If m' = 1,
then n = 2^{s+2} + 2. Otherwise m' ≥ 3, and the theorem applies with m = m' and k = 2^s. ∎

## 1. The construction

Fix m ≥ 3 odd and k ≥ 1. Put N = n − 1 = 4mk + 1. For a residue r ∈ {0, …, m−1}, let
s(r) = +1 if r is even and s(r) = −1 if r is odd. For d ≥ 0, write d = qm + r with 0 ≤ r < m, and
define the *line value*

| residue r of d | ℓ(d) |
|---|---|
| r = 0 | q |
| r odd | 4k(r+1) + 1 − q |
| r even, r ≥ 2 | 4k(m+1−r) + 2 + q |

and the off-diagonal values

  v(d) = ℓ(d) + [d = 0] + [d = N−1] − [d = N],

where [·] is 1 when the condition holds and 0 otherwise.

**Lemma 1 (a permutation).** v(0) = 1, and v maps {1, …, N} bijectively onto {1, …, N}.

*Proof.* Write d = r + mq with 1 ≤ d ≤ N.
- r = 0 and d < N−1: v(d) = q takes the values 1, …, 4k−1.
- d = N−1 = 4km: v = 4k + 1.
- d = N = 1 + 4km: v = ℓ(N) − 1 = (8k + 1 − 4k) − 1 = 4k.
- r odd and q ≤ 4k−1: v(d) = 4kb + 2 + (4k−1−q) with b = r.
- r even and r ≥ 2 (then q ≤ 4k−1): v(d) = 4kb + 2 + q with b = m+1−r.

In the last two cases the "block" b runs through 1, …, m−1. Odd b comes from r = b and even b
from r = m+1−b, and within a block the offset runs through 0, …, 4k−1. So these cases cover
{4k+2, …, 4km+1} exactly once, and the first three cover {1, …, 4k+1}. ∎

Equivalently, the residue classes receive runs of consecutive values in the order
0, 1, m−1, 3, m−3, …, m−2, 2. The values increase along even residues and decrease along odd
ones. Finally the values at distances N−1 and N are exchanged. For example, n = 22 (m = 5, k = 1)
gives

  v(1..21) = 9, 18, 17, 10, 1, 8, 19, 16, 11, 2, 7, 20, 15, 12, 3, 6, 21, 14, 13, 5, 4,

and det T = −1.

## 2. The line function

**Lemma 2.** (a) ℓ(d + m) = ℓ(d) + s(d mod m) for all d ≥ 0; also ℓ(0) = 0 and ℓ(m) = 1.
(b) Pairing: ℓ(t) = ℓ(m−t) − s(m−t) for 1 ≤ t ≤ m−1.
(c) s(t) + s(m−t) = 0 for 0 ≤ t ≤ m, because m is odd.

*Proof.* (a) Adding m increases q by one and keeps r fixed.
(b) If t is odd, then m−t is even, ℓ(t) = 4k(t+1) + 1 and ℓ(m−t) = 4k(t+1) + 2.
If t is even, then m−t is odd, ℓ(t) = 4k(m+1−t) + 2 and ℓ(m−t) = 4k(m+1−t) + 1. ∎

## 3. Stride-m second differences

Put ε(d) = [d = N−1] − [d = N].

**Lemma 3.** For 2m ≤ i ≤ N and 0 ≤ j ≤ N,

  v(|i−j|) − 2v(|i−m−j|) + v(|i−2m−j|) = [j = i] + [j = i−2m] + ε(|i−j|) + ε(|i−2m−j|).

*Proof.* First, the second difference of ℓ alone is 2·[j = i−m]:
- if j ≥ i, the three distances form an arithmetic progression of step m (apply Lemma 2a twice);
- if j ≤ i−2m, the same argument applies;
- if i−2m < j < i, put t = i−j. If t < m, use Lemma 2a and 2b. If t = m, the value is
  ℓ(m) − 2ℓ(0) + ℓ(m) = 2. If t > m, use Lemma 2a, 2b and 2c.

The [d = 0] term of v contributes [j = i] − 2[j = i−m] + [j = i−2m], which cancels the 2·[j = i−m].
The middle distance |i−m−j| is at most N−m < N−1, so ε contributes only through the two outer
distances. ∎

## 4. Folding a kernel vector

From here on, R is any commutative ring and x = (x_0, …, x_N) ∈ R^{N+1} satisfies Tx = 0, that is,
Σ_j v(|i−j|) x_j = 0 for every i.

**Lemma 4.** x_0 = x_N = 0, and x_{1+r+2mq} = (−1)^q x_{1+r} for 0 ≤ r < 2m and 0 ≤ q < 2k.

*Proof.* Combine rows i, i−m and i−2m with coefficients 1, −2, 1 and apply Lemma 3. This gives,
for 2m ≤ i ≤ N,

  x_i + x_{i−2m} + Σ_j (ε(|i−j|) + ε(|i−2m−j|)) x_j = 0.

The ε-terms vanish for 2m+2 ≤ i ≤ N−2, which leaves x_i = −x_{i−2m}. The four remaining rows are:
- i = 2m: x_{2m} + x_0 + x_{N−1} − x_N = 0
- i = 2m+1: x_{2m+1} + x_1 + x_N = 0
- i = N−1: x_{N−1} + x_{N−1−2m} + x_0 = 0
- i = N: x_N + x_{N−2m} + x_1 − x_0 = 0

Now N−1−2m = 2m + 2m(2k−2) and N−2m = (2m+1) + 2m(2k−2). The regular relations therefore give
x_{N−1−2m} = x_{2m} and x_{N−2m} = x_{2m+1} (an even number of sign changes). Substituting:
- rows 2m and N−1 together give x_N = 0;
- rows 2m+1 and N together give x_0 = 0.

Then x_i = −x_{i−2m} holds for every 2m+1 ≤ i ≤ N−1, and induction on q gives the claim. ∎

## 5. The folded equations

Write y_j = x_j for 1 ≤ j ≤ 2m. Since x_0 = x_N = 0 and {1, …, N−1} = {1 + r + 2mq}, row i becomes

  Σ_{r<2m} A(i, r) y_{1+r} = 0,   A(i, r) = Σ_{q<2k} (−1)^q v(|i − 1 − r − 2mq|).

**Lemma 5.** For 0 ≤ i < 2m and 0 ≤ r < 2m,

  A(i, r) = −2k·s((1 + r + 2m − i) mod m) + [i = 1+r] + 2[i = 1+r+m] − [i = 0 and r = 2m−1].

*Proof.* Put j = 1 + r and d₀ = j + 2m − i ∈ [2, 4m].
- The terms q ≥ 1 have distance d₀ + 2m(q−1). By Lemma 2a they equal ℓ(d₀) + 2(q−1)·s(d₀ mod m),
  except for one correction. The distance N−1 occurs only for d₀ = 4m (that is, i = 0 and j = 2m)
  at q = 2k−1, where it adds +1.
- Using Σ_{q=1}^{2k−1} (−1)^q = −1 and Σ_{q=1}^{2k−1} (−1)^q (q−1) = −(k−1), the terms q ≥ 1 sum
  to −ℓ(d₀) − 2(k−1)s − [i = 0 and j = 2m].
- The q = 0 term is ℓ(|i−j|) + [i = j]. By Lemma 2, ℓ(|i−j|) − ℓ(d₀) = −2s(d₀ mod m) + 2[i = j+m].

Adding everything gives the formula. ∎

## 6. Sparse equations and closed forms

Put c = 4k. Because m is odd, s((a+1) mod m) + s(a mod m) = 2·[a+1 ≡ 0 (mod m)]. Adding
consecutive folded rows (P_i = row i + row i+1) therefore leaves only a few terms:

- (P_0)  y_1 − c y_m − (c+1) y_{2m} = 0
- (P_i)  (1−c) y_i + y_{i+1} − c y_{i+m} = 0   for 1 ≤ i ≤ m−1
- (P_m)  (1−c) y_m + y_{m+1} − c y_{2m} + 2y_1 = 0
- (P_i)  (2−c) y_{i−m} + 2y_{i−m+1} + (1−c) y_i + y_{i+1} = 0   for m+1 ≤ i ≤ 2m−2

Row 0 by itself gives

- (E)  −2k·S − y_{2m} = 0,   where S = Σ_{r<2m} s((1+r) mod m) y_{1+r}.

**Lemma 6 (recurrences).** For 0 ≤ t ≤ m−3:
- y_{t+1} + y_{t+2} + y_{t+m+1} + y_{t+m+2} = 0, which is P_{t+1+m} − P_{t+1};
- y_{t+1} + 2y_{t+2} + y_{t+3} = 0, which is P_{t+1} + P_{t+2} + c·(the previous relation).

**Lemma 7 (closed forms).**
- y_{e+1} = (−1)^e ((1−e) y_1 − e y_2) for 0 ≤ e ≤ m−1.
- y_{m+1+j} = (−1)^j (y_{m+1} + j(y_1 + y_2)) for 0 ≤ j ≤ m−2.

Hence y_m = (2−m) y_1 − (m−1) y_2 and

  S = (3−2m) y_1 − (m−1) y_2 − (m−1) y_{m+1} + y_{2m}.

*Proof.* Induction, using Lemma 6. For S, pair the term r with the term m + r for r ≤ m−2: each
pair contributes −y_1 − y_{m+1}. The terms r = m−1 and r = 2m−1 contribute y_m and y_{2m}. ∎

## 7. The 4 × 4 core

Substituting Lemma 7 into P_1, P_0, P_m and E gives M z = 0 for z = (y_1, y_2, y_{m+1}, y_{2m}), where

| equation | y_1 | y_2 | y_{m+1} | y_{2m} |
|---|---|---|---|---|
| P_1 | 1−c | 1 | −c | 0 |
| P_0 | 1 − c(2−m) | c(m−1) | 0 | −(c+1) |
| P_m | (1−c)(2−m) + 2 | −(1−c)(m−1) | 1 | −c |
| E | −2k(3−2m) | 2k(m−1) | 2k(m−1) | −2k−1 |

**Lemma 8.** det M = 1 identically, as a polynomial in m and k. The adjugate of M has integer
polynomial entries; it is written out in `scripts/check_lemmas.py` and used as the
`linear_combination` coefficients in the Lean proof.

So z = 0. By Lemma 7 every y_j = 0, and by Lemma 4, x = 0.

## 8. Conclusion

Take R = 𝔽_p for a prime p. T is injective over 𝔽_p, so p does not divide det T. This holds for
every prime p, so |det T| = 1. (This is the same final step as `unit_of_prime_kernel` in the merged
lefttosolve reduction `oeis-a374242.R1`.) ∎

## Map to the Lean file

| Statement | Lean name(s) in `lean/A374242Unit.lean` |
|---|---|
| ℓ, v | `Vl`, `V` |
| Lemma 1 | `V_bounds`, `V_surj`, `sigF_bij`, `toep_sigma` |
| Lemma 2 | `Vl_add`, `Vl_add_mul`, `pairing`, `sgn_opp` |
| Lemma 3 | `Vl_sd`, `V_sd` |
| Lemma 4 | `row_comb`, `relations`, `chain`, `fold` |
| Lemma 5 | `first_rows`, `Vl_diff`, `alt_sum`, `A_formula`, `rows` |
| Section 6 | `sgn_pair`, `Acoef_pair`, `coef_P0`, `coef_Plow`, `coef_Pm`, `coef_Phigh`, `coef_E0`, `eqs` |
| Lemmas 6–7 | `closed1`, `closed2`, `sum_S` |
| Lemma 8 and x = 0 | `half_zero`, `kernel_zero` |
| Section 8 | `unit_of_prime_kernel'`, `family` |
| Corollary | `unit_of_not_two_pow` |

## What remains open

- **n = 2^a + 2.** The construction needs an odd m ≥ 3 dividing (n−2)/4, so it says nothing
  about n = 6, 10, 18, 34, 66, …. The OEIS data gives a(6) = a(10) = 9, so these dimensions may be
  genuinely exceptional. a(18) is not known. Among all residue-fold permutations with stride 3
  or 5 at n = 18 (any class order and directions, with or without one transposition: 532,656
  candidates), none has |det| = 1 (`scripts/search_n18.py`).
- **Odd n.** Not addressed here.
