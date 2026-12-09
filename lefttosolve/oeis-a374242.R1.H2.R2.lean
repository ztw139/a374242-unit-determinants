import OMAReductions.R_oeis_a374242_R1
import Mathlib

-- Reduction oeis-a374242.R1.H2.R2 of step oeis-a374242.R1.H2
-- Credit: @ztw139

/-!
# Unit determinants in every dimension 4mk+2 with m odd

For odd `m ≥ 3` and `k ≥ 1`, put `n = 4mk+2` and `N = n-1`. Group the distances `1..N` by their
residue modulo `m`. The residue classes receive runs of consecutive values in the order
`0, 1, m-1, 3, m-3, …, m-2, 2`: increasing along even residues and decreasing along odd ones.
Finally the values at distances `N-1` and `N` are exchanged. The resulting symmetric Toeplitz
matrix has determinant `-1`; this file proves that its absolute value is `1`. (For `m = 3`
this is the `12t+14` family found earlier for this step, in pull request 226071.)

Proof. Over any commutative ring, a kernel vector `x` of the matrix satisfies:
* the stride-`m` second differences of the rows, which fold every coordinate into
  `± x_(1+r)` with `r < 2m`, and force `x_0 = x_N = 0`;
* sums of consecutive folded rows, which are sparse;
* two linear recurrences with explicit closed forms;
* one dense equation that is evaluated in closed form.
What remains is a `4 × 4` system of determinant `1`, so `x = 0`. Over `ZMod p` for every
prime `p`, this makes the integer determinant a unit.

The dimensions `n ≡ 2 (mod 4)` that do not have this form are exactly `n = 2^a + 2`. These
are the two hypotheses, split by the parity of `a` (equivalently `n mod 12 = 6` or `10`).
-/

namespace OddFold

/-- Sign of a residue class: even residues increase, odd residues decrease. -/
private def sgn (r : ℕ) : ℤ := if r % 2 = 0 then 1 else -1

/-- The affine value on each residue class modulo `m`. -/
private def Vl (m k d : ℕ) : ℤ :=
  if d % m = 0 then ((d / m : ℕ) : ℤ)
  else if d % m % 2 = 1 then 4 * (k : ℤ) * (((d % m : ℕ) : ℤ) + 1) + 1 - ((d / m : ℕ) : ℤ)
  else 4 * (k : ℤ) * ((m : ℤ) + 1 - ((d % m : ℕ) : ℤ)) + 2 + ((d / m : ℕ) : ℤ)

theorem Vl_add (m k d : ℕ) (hm : 0 < m) : Vl m k (d + m) = Vl m k d + sgn (d % m) := by
  have h1 : (d + m) % m = d % m := Nat.add_mod_right d m
  have h2 : (d + m) / m = d / m + 1 := Nat.add_div_right d hm
  unfold Vl sgn
  rw [h1, h2]
  generalize d % m = r
  generalize d / m = q
  split_ifs <;> first | omega | (push_cast; ring)

theorem Vl_add_mul (m k d t : ℕ) (hm : 0 < m) :
    Vl m k (d + m * t) = Vl m k d + (t : ℤ) * sgn (d % m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : d + m * (t + 1) = (d + m * t) + m := by ring
    have hmod : (d + m * t) % m = d % m := Nat.add_mul_mod_self_left d m t
    rw [e, Vl_add m k _ hm, ih, hmod]
    push_cast; ring

theorem Vl_zero (m k : ℕ) : Vl m k 0 = 0 := by simp [Vl]

theorem Vl_m (m k : ℕ) (hm : 0 < m) : Vl m k m = 1 := by
  have := Vl_add m k 0 hm
  simp only [zero_add, Vl_zero, Nat.zero_mod, sgn] at this
  simpa using this

theorem Vl_small (m k t : ℕ) (h1 : 0 < t) (h2 : t < m) :
    Vl m k t = if t % 2 = 1 then 4 * (k : ℤ) * ((t : ℤ) + 1) + 1
      else 4 * (k : ℤ) * ((m : ℤ) + 1 - (t : ℤ)) + 2 := by
  have hmod : t % m = t := Nat.mod_eq_of_lt h2
  have hdiv : t / m = 0 := Nat.div_eq_of_lt h2
  unfold Vl
  rw [hmod, hdiv]
  split_ifs <;> first | omega | (push_cast; ring) | simp_all

/-- Pairing: the class `m - t` continued one step backwards meets the value at `t`. -/
theorem pairing (m k t : ℕ) (hmo : m % 2 = 1) (h1 : 1 ≤ t) (h2 : t < m) :
    Vl m k t = Vl m k (m - t) - sgn (m - t) := by
  rw [Vl_small m k t (by omega) h2, Vl_small m k (m - t) (by omega) (by omega)]
  unfold sgn
  have hc : ((m - t : ℕ) : ℤ) = (m : ℤ) - t := by push_cast [Nat.cast_sub (le_of_lt h2)]; ring
  rw [hc]
  split_ifs <;> first | omega | ring

theorem sgn_opp (m t : ℕ) (hmo : m % 2 = 1) (h : t ≤ m) : sgn t + sgn (m - t) = 0 := by
  unfold sgn; split_ifs <;> omega

/-- Stride-`m` second difference of the line values along any row. -/
theorem Vl_sd (m k i j : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hi : 2 * m ≤ i) :
    Vl m k (Nat.dist i j) - 2 * Vl m k (Nat.dist (i - m) j) + Vl m k (Nat.dist (i - 2 * m) j)
      = if j + m = i then 2 else 0 := by
  have hm : 0 < m := by omega
  rcases le_or_gt i j with hij | hij
  · -- j ≥ i : an arithmetic progression d, d+m, d+2m
    have e1 : Nat.dist i j = j - i := by unfold Nat.dist; omega
    have e2 : Nat.dist (i - m) j = (j - i) + m := by unfold Nat.dist; omega
    have e3 : Nat.dist (i - 2 * m) j = ((j - i) + m) + m := by unfold Nat.dist; omega
    rw [e1, e2, e3, Vl_add m k (j - i + m) hm, Vl_add m k (j - i) hm, Nat.add_mod_right,
      if_neg (by omega)]
    ring
  rcases le_or_gt (j + 2 * m) i with hji | hji
  · have e1 : Nat.dist i j = ((i - 2 * m - j) + m) + m := by unfold Nat.dist; omega
    have e2 : Nat.dist (i - m) j = (i - 2 * m - j) + m := by unfold Nat.dist; omega
    have e3 : Nat.dist (i - 2 * m) j = i - 2 * m - j := by unfold Nat.dist; omega
    rw [e1, e2, e3, Vl_add m k (i - 2 * m - j + m) hm, Vl_add m k (i - 2 * m - j) hm,
      Nat.add_mod_right, if_neg (by omega)]
    ring
  -- middle: t = i - j ∈ [1, 2m-1]
  rcases lt_trichotomy (i - j) m with ht | ht | ht
  · have e1 : Nat.dist i j = i - j := by unfold Nat.dist; omega
    have e2 : Nat.dist (i - m) j = m - (i - j) := by unfold Nat.dist; omega
    have e3 : Nat.dist (i - 2 * m) j = (m - (i - j)) + m := by unfold Nat.dist; omega
    rw [e1, e2, e3, Vl_add m k _ hm, Nat.mod_eq_of_lt (by omega : m - (i - j) < m),
      pairing m k (i - j) hmo (by omega) ht, if_neg (by omega)]
    ring
  · have e1 : Nat.dist i j = m := by unfold Nat.dist; omega
    have e2 : Nat.dist (i - m) j = 0 := by unfold Nat.dist; omega
    have e3 : Nat.dist (i - 2 * m) j = m := by unfold Nat.dist; omega
    rw [e1, e2, e3, Vl_m m k hm, Vl_zero, if_pos (by omega)]
    norm_num
  · have e1 : Nat.dist i j = (i - j - m) + m := by unfold Nat.dist; omega
    have e2 : Nat.dist (i - m) j = i - j - m := by unfold Nat.dist; omega
    have e3 : Nat.dist (i - 2 * m) j = m - (i - j - m) := by unfold Nat.dist; omega
    rw [e1, e2, e3, Vl_add m k _ hm, Nat.mod_eq_of_lt (by omega : i - j - m < m),
      pairing m k (i - j - m) hmo (by omega) (by omega), if_neg (by omega)]
    have := sgn_opp m (i - j - m) hmo (by omega)
    linarith


/-- The actual off-diagonal value: the line, plus the diagonal, plus the swap of the last two. -/
private def V (m k d : ℕ) : ℤ :=
  Vl m k d + (if d = 0 then 1 else 0) + (if d = 4 * m * k then 1 else 0)
    - (if d = 4 * m * k + 1 then 1 else 0)

theorem V_sd (m k i j : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (hi : 2 * m ≤ i)
    (hiN : i ≤ 4 * m * k + 1) (hj : j ≤ 4 * m * k + 1) :
    V m k (Nat.dist i j) - 2 * V m k (Nat.dist (i - m) j) + V m k (Nat.dist (i - 2 * m) j) =
      (if j = i then 1 else 0) + (if j + 2 * m = i then 1 else 0)
      + ((if Nat.dist i j = 4 * m * k then 1 else 0) - (if Nat.dist i j = 4 * m * k + 1 then 1 else 0)
      + (if Nat.dist (i - 2 * m) j = 4 * m * k then 1 else 0)
      - (if Nat.dist (i - 2 * m) j = 4 * m * k + 1 then 1 else 0)) := by
  have hM : 4 * m ≤ 4 * m * k := Nat.le_mul_of_pos_right _ hk
  have a1 : Nat.dist i j = 0 ↔ j = i := by unfold Nat.dist; omega
  have a2 : Nat.dist (i - m) j = 0 ↔ j + m = i := by unfold Nat.dist; omega
  have a3 : Nat.dist (i - 2 * m) j = 0 ↔ j + 2 * m = i := by unfold Nat.dist; omega
  have b1 : ¬ Nat.dist (i - m) j = 4 * m * k := by unfold Nat.dist; omega
  have b2 : ¬ Nat.dist (i - m) j = 4 * m * k + 1 := by unfold Nat.dist; omega
  have h := Vl_sd m k i j hm3 hmo hi
  unfold V
  simp only [a1, a2, a3, b1, b2, if_false]
  by_cases h' : j + m = i
  · simp only [h', if_true] at h ⊢; linarith
  · simp only [h', if_false] at h ⊢; linarith

section Kernel
variable {R : Type*} [CommRing R]

theorem sum_ite_single (L a : ℕ) (x : ℕ → R) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ j < L, (P j ↔ j = a)) (ha : a < L) :
    ∑ j ∈ Finset.range L, (if P j then x j else 0) = x a := by
  rw [Finset.sum_congr rfl (g := fun j => if j = a then x j else 0)]
  · simp [ha]
  · intro j hj
    have := h j (Finset.mem_range.mp hj)
    by_cases hp : P j <;> simp_all

theorem sum_ite_none (L : ℕ) (x : ℕ → R) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ j < L, ¬ P j) : ∑ j ∈ Finset.range L, (if P j then x j else 0) = 0 :=
  Finset.sum_eq_zero (fun j hj => if_neg (h j (Finset.mem_range.mp hj)))

/-- The kernel equations, one per row. -/
private def KerEq (m k : ℕ) (x : ℕ → R) : Prop :=
  ∀ i ≤ 4 * m * k + 1,
    ∑ j ∈ Finset.range (4 * m * k + 2), (V m k (Nat.dist i j) : R) * x j = 0

theorem row_comb (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) (i : ℕ) (hi : 2 * m ≤ i) (hiN : i ≤ 4 * m * k + 1) :
    x i + x (i - 2 * m)
      + (∑ j ∈ Finset.range (4 * m * k + 2), (if Nat.dist i j = 4 * m * k then x j else 0)
      - ∑ j ∈ Finset.range (4 * m * k + 2), (if Nat.dist i j = 4 * m * k + 1 then x j else 0)
      + ∑ j ∈ Finset.range (4 * m * k + 2), (if Nat.dist (i - 2 * m) j = 4 * m * k then x j else 0)
      - ∑ j ∈ Finset.range (4 * m * k + 2),
          (if Nat.dist (i - 2 * m) j = 4 * m * k + 1 then x j else 0)) = 0 := by
  have e0 := hE i hiN
  have e1 := hE (i - m) (by omega)
  have e2 := hE (i - 2 * m) (by omega)
  have key : ∑ j ∈ Finset.range (4 * m * k + 2),
      (((V m k (Nat.dist i j) - 2 * V m k (Nat.dist (i - m) j)
        + V m k (Nat.dist (i - 2 * m) j) : ℤ) : R) * x j) = 0 := by
    have : ∀ j ∈ Finset.range (4 * m * k + 2),
        (((V m k (Nat.dist i j) - 2 * V m k (Nat.dist (i - m) j)
          + V m k (Nat.dist (i - 2 * m) j) : ℤ) : R) * x j)
        = (V m k (Nat.dist i j) : R) * x j - 2 * ((V m k (Nat.dist (i - m) j) : R) * x j)
          + (V m k (Nat.dist (i - 2 * m) j) : R) * x j := by
      intro j _; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, e0, e1, e2]
    ring
  have pw : ∀ j ∈ Finset.range (4 * m * k + 2),
      (((V m k (Nat.dist i j) - 2 * V m k (Nat.dist (i - m) j)
        + V m k (Nat.dist (i - 2 * m) j) : ℤ) : R) * x j)
      = (if j = i then x j else 0) + (if j = i - 2 * m then x j else 0)
        + ((if Nat.dist i j = 4 * m * k then x j else 0)
        - (if Nat.dist i j = 4 * m * k + 1 then x j else 0)
        + (if Nat.dist (i - 2 * m) j = 4 * m * k then x j else 0)
        - (if Nat.dist (i - 2 * m) j = 4 * m * k + 1 then x j else 0)) := by
    intro j hj
    have hjN : j ≤ 4 * m * k + 1 := by have := Finset.mem_range.mp hj; omega
    rw [V_sd m k i j hm3 hmo hk hi hiN hjN]
    have c : (j + 2 * m = i) ↔ (j = i - 2 * m) := by omega
    simp only [c]
    push_cast
    simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl pw] at key
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
    if_pos (Finset.mem_range.mpr (by omega))] at key
  linear_combination key

/-- The five kinds of folded relations. -/
theorem relations (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) :
    (∀ i, 2 * m + 2 ≤ i → i + 1 ≤ 4 * m * k → x i + x (i - 2 * m) = 0) ∧
    x (2 * m) + x 0 + x (4 * m * k) - x (4 * m * k + 1) = 0 ∧
    x (2 * m + 1) + x 1 + x (4 * m * k + 1) = 0 ∧
    x (4 * m * k) + x (4 * m * k - 2 * m) + x 0 = 0 ∧
    x (4 * m * k + 1) + x (4 * m * k + 1 - 2 * m) + x 1 - x 0 = 0 := by
  have hM : 4 * m ≤ 4 * m * k := Nat.le_mul_of_pos_right _ hk
  set L := 4 * m * k + 2 with hL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hiN
    have h := row_comb m k hm3 hmo hk x hE i (by omega) (by omega)
    rw [sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega)] at h
    linear_combination h
  · have h := row_comb m k hm3 hmo hk x hE (2 * m) le_rfl (by omega)
    rw [sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_single L (4 * m * k) x _ (by intro j hj; unfold Nat.dist; omega) (by omega),
      sum_ite_single L (4 * m * k + 1) x _ (by intro j hj; unfold Nat.dist; omega) (by omega)] at h
    simp only [Nat.sub_self] at h
    linear_combination h
  · have h := row_comb m k hm3 hmo hk x hE (2 * m + 1) (by omega) (by omega)
    rw [sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_single L (4 * m * k + 1) x _ (by intro j hj; unfold Nat.dist; omega) (by omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega)] at h
    have e : 2 * m + 1 - 2 * m = 1 := by omega
    rw [e] at h
    linear_combination h
  · have h := row_comb m k hm3 hmo hk x hE (4 * m * k) (by omega) (by omega)
    rw [sum_ite_single L 0 x _ (by intro j hj; unfold Nat.dist; omega) (by omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega)] at h
    linear_combination h
  · have h := row_comb m k hm3 hmo hk x hE (4 * m * k + 1) (by omega) (by omega)
    rw [sum_ite_single L 1 x _ (by intro j hj; unfold Nat.dist; omega) (by omega),
      sum_ite_single L 0 x _ (by intro j hj; unfold Nat.dist; omega) (by omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega),
      sum_ite_none L x _ (by intro j hj; unfold Nat.dist; omega)] at h
    linear_combination h


theorem chain (m k : ℕ) (x : ℕ → R)
    (hreg : ∀ i, 2 * m + 2 ≤ i → i + 1 ≤ 4 * m * k → x i + x (i - 2 * m) = 0)
    (a : ℕ) (ha : 2 ≤ a) : ∀ q, a + 2 * m * q + 1 ≤ 4 * m * k →
      x (a + 2 * m * q) = (-1) ^ q * x a := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hq
    have e : a + 2 * m * (q + 1) = (a + 2 * m * q) + 2 * m := by ring
    have h := hreg (a + 2 * m * (q + 1)) (by rw [e]; omega) hq
    rw [e, Nat.add_sub_cancel] at h
    have ih' := ih (by rw [e] at hq; omega)
    rw [e]
    linear_combination h - ih'

/-- Folding: both ends vanish and every coordinate is a signed copy of one in `[1, 2m]`. -/
theorem fold (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) :
    x 0 = 0 ∧ x (4 * m * k + 1) = 0 ∧
    ∀ r q, r < 2 * m → q < 2 * k → x (1 + r + 2 * m * q) = (-1) ^ q * x (1 + r) := by
  obtain ⟨hreg, h2m, h2m1, hM, hM1⟩ := relations m k hm3 hmo hk x hE
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have eM : 4 * m * (k' + 1) = 2 * m + 2 * m * (2 * k') + 2 * m := by ring
  -- the two long chains
  have c1 := chain m (k' + 1) x hreg (2 * m) (by omega) (2 * k') (by rw [eM]; omega)
  have c2 := chain m (k' + 1) x hreg (2 * m + 1) (by omega) (2 * k') (by rw [eM]; omega)
  have p : ((-1 : R)) ^ (2 * k') = 1 := by rw [pow_mul]; simp
  rw [p, one_mul] at c1 c2
  have i1 : 4 * m * (k' + 1) - 2 * m = 2 * m + 2 * m * (2 * k') := by rw [eM]; omega
  have i2 : 4 * m * (k' + 1) + 1 - 2 * m = 2 * m + 1 + 2 * m * (2 * k') := by rw [eM]; omega
  rw [i1, c1] at hM
  rw [i2, c2] at hM1
  have hN : x (4 * m * (k' + 1) + 1) = 0 := by linear_combination hM - h2m
  have h0 : x 0 = 0 := by linear_combination -hM1 + h2m1 + hN - hN
  refine ⟨h0, hN, ?_⟩
  -- every step of size 2m inside [2m+1, M] flips the sign
  have step : ∀ i, 2 * m + 1 ≤ i → i ≤ 4 * m * (k' + 1) → x i = -x (i - 2 * m) := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i (2 * m + 2) with h | h
    · have : i = 2 * m + 1 := by omega
      subst this
      rw [show 2 * m + 1 - 2 * m = 1 by omega]
      linear_combination h2m1 - hN
    rcases Nat.lt_or_ge (i + 1) (4 * m * (k' + 1) + 1) with h' | h'
    · linear_combination hreg i h (by omega)
    · have : i = 4 * m * (k' + 1) := by omega
      subst this
      rw [i1, c1]
      linear_combination hM - h0
  intro r q hr hq
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 1 + r + 2 * m * (q + 1) = (1 + r + 2 * m * q) + 2 * m := by ring
    have hb : 1 + r + 2 * m * (q + 1) ≤ 4 * m * (k' + 1) := by
      have : 2 * m * (q + 1) ≤ 2 * m * (2 * k' + 1) := Nat.mul_le_mul_left _ (by omega)
      have e2 : 4 * m * (k' + 1) = 2 * m * (2 * k' + 1) + 2 * m := by ring
      omega
    rw [step _ (by rw [e]; omega) hb, e, Nat.add_sub_cancel, ih (by omega), pow_succ]
    ring

/-- Splitting `[0, 1 + L*Q)` into the point `0` and `Q` blocks of length `L`. -/
theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) : ∀ Q,
    ∑ j ∈ Finset.range (1 + L * Q), f j
      = f 0 + ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range L, f (1 + r + L * q) := by
  intro Q
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show 1 + L * (Q + 1) = (1 + L * Q) + L by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ, add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    ring

/-- The first `2m` equations become a `2m × 2m` system in `x 1, …, x (2m)`. -/
theorem first_rows (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) (i : ℕ) (hi : i ≤ 4 * m * k + 1) :
    ∑ r ∈ Finset.range (2 * m),
      ((∑ q ∈ Finset.range (2 * k), (-1 : ℤ) ^ q * V m k (Nat.dist i (1 + r + 2 * m * q)) : ℤ) : R)
        * x (1 + r) = 0 := by
  obtain ⟨h0, hN, hfold⟩ := fold m k hm3 hmo hk x hE
  have e := hE i hi
  rw [show 4 * m * k + 2 = (1 + 2 * m * (2 * k)) + 1 by ring, Finset.sum_range_succ,
    sum_blocks _ (2 * m) (2 * k)] at e
  rw [show 1 + 2 * m * (2 * k) = 4 * m * k + 1 by ring, hN, h0] at e
  simp only [mul_zero, zero_add, add_zero] at e
  rw [← e, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [hfold r q (Finset.mem_range.mp hr) (Finset.mem_range.mp hq)]
  ring


end Kernel

theorem Vl_diff (m k i j : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * m)
    (hi : i < 2 * m) :
    Vl m k (Nat.dist i j) - Vl m k (j + 2 * m - i)
      = -2 * sgn ((j + 2 * m - i) % m) + (if i = j + m then 2 else 0) := by
  have hm : 0 < m := by omega
  rcases le_or_gt i j with hij | hij
  · have e1 : Nat.dist i j = j - i := by unfold Nat.dist; omega
    have e2 : j + 2 * m - i = (j - i + m) + m := by omega
    rw [e1, e2, Vl_add m k (j - i + m) hm, Vl_add m k (j - i) hm, if_neg (by omega)]
    simp only [Nat.add_mod_right]
    ring
  rcases lt_trichotomy (i - j) m with ht | ht | ht
  · have e1 : Nat.dist i j = i - j := by unfold Nat.dist; omega
    have e2 : j + 2 * m - i = (m - (i - j)) + m := by omega
    rw [e1, e2, Vl_add m k _ hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - (i - j) < m),
      pairing m k (i - j) hmo (by omega) ht, if_neg (by omega)]
    ring
  · have e1 : Nat.dist i j = m := by unfold Nat.dist; omega
    have e2 : j + 2 * m - i = m := by omega
    rw [e1, e2, Nat.mod_self, if_pos (by omega)]
    simp [sgn]
  · have e1 : Nat.dist i j = (i - j - m) + m := by unfold Nat.dist; omega
    have e2 : j + 2 * m - i = m - (i - j - m) := by omega
    rw [e1, e2, Vl_add m k _ hm, Nat.mod_eq_of_lt (by omega : i - j - m < m),
      Nat.mod_eq_of_lt (by omega : m - (i - j - m) < m),
      pairing m k (i - j - m) hmo (by omega) (by omega), if_neg (by omega)]
    have := sgn_opp m (i - j - m) hmo (by omega)
    linarith

theorem alt_sum (a b : ℤ) : ∀ n : ℕ,
    ∑ q ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ (q + 1) * (a + (q : ℤ) * b) = -a - (n : ℤ) * b := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1 : ℤ) ^ (2 * n + 1 + 1) = 1 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul]; simp
    have h2 : (-1 : ℤ) ^ (2 * n + 1 + 1 + 1) = -1 := by rw [pow_succ, h1]; ring
    rw [h1, h2]; push_cast; ring

/-- The folded coefficients. -/
private def Acoef (m k i r : ℕ) : ℤ :=
  -2 * (k : ℤ) * sgn ((1 + r + 2 * m - i) % m) + (if i = 1 + r then 1 else 0)
    + (if i = 1 + r + m then 2 else 0) - (if i = 0 ∧ r = 2 * m - 1 then 1 else 0)

theorem A_formula (m k i r : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (hi : i < 2 * m)
    (hr : r < 2 * m) :
    ∑ q ∈ Finset.range (2 * k), (-1 : ℤ) ^ q * V m k (Nat.dist i (1 + r + 2 * m * q))
      = Acoef m k i r := by
  have hm : 0 < m := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set d0 := 1 + r + 2 * m - i with hd0
  set s := sgn (d0 % m) with hs
  rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by ring, Finset.sum_range_succ']
  have hM : 4 * m * (k' + 1) = 4 * m + 4 * m * k' := by ring
  -- the q ≥ 1 terms
  have term : ∀ q ∈ Finset.range (2 * k' + 1),
      (-1 : ℤ) ^ (q + 1) * V m (k' + 1) (Nat.dist i (1 + r + 2 * m * (q + 1)))
        = (-1 : ℤ) ^ (q + 1) * (Vl m (k' + 1) d0 + (q : ℤ) * (2 * s))
          + (-1 : ℤ) ^ (q + 1) * (if q = 2 * k' ∧ d0 = 4 * m then 1 else 0) := by
    intro q hq
    have hq' := Finset.mem_range.mp hq
    have e : Nat.dist i (1 + r + 2 * m * (q + 1)) = d0 + m * (2 * q) := by
      have : 2 * m * (q + 1) = 2 * m + m * (2 * q) := by ring
      unfold Nat.dist; omega
    have hP : m * (2 * q) ≤ 4 * m * k' := by
      have := Nat.mul_le_mul_left m (show 2 * q ≤ 4 * k' by omega); linarith
    have hP2 : q < 2 * k' → m * (2 * q) + 2 * m ≤ 4 * m * k' := by
      intro h
      have := Nat.mul_le_mul_left m (show 2 * q + 2 ≤ 4 * k' by omega); linarith
    have hP3 : q = 2 * k' → m * (2 * q) = 4 * m * k' := by intro h; subst h; ring
    rw [e]
    unfold V
    rw [Vl_add_mul m (k' + 1) d0 (2 * q) hm]
    have c1 : ¬ d0 + m * (2 * q) = 0 := by omega
    have c3 : ¬ d0 + m * (2 * q) = 4 * m * (k' + 1) + 1 := by
      rcases Nat.lt_or_ge q (2 * k') with h | h
      · have := hP2 h; omega
      · have := hP3 (by omega); omega
    have c2 : (d0 + m * (2 * q) = 4 * m * (k' + 1)) ↔ (q = 2 * k' ∧ d0 = 4 * m) := by
      rcases Nat.lt_or_ge q (2 * k') with h | h
      · have := hP2 h; omega
      · have := hP3 (by omega); omega
    rw [if_neg c1, if_neg c3]
    simp only [c2]
    push_cast
    ring
  rw [Finset.sum_congr rfl term, Finset.sum_add_distrib, alt_sum]
  have ind : ∑ q ∈ Finset.range (2 * k' + 1),
      (-1 : ℤ) ^ (q + 1) * (if q = 2 * k' ∧ d0 = 4 * m then 1 else 0)
        = -(if d0 = 4 * m then 1 else 0) := by
    by_cases hd : d0 = 4 * m
    · simp only [hd, and_true, if_true, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
      rw [pow_succ, pow_mul]; simp
    · simp [hd]
  rw [ind]
  -- the q = 0 term
  simp only [pow_zero, one_mul, mul_zero, add_zero]
  have hd0' : Nat.dist i (1 + r) ≤ 2 * m := by unfold Nat.dist; omega
  have hq0 := Vl_diff m (k' + 1) i (1 + r) hm3 hmo (by omega) (by omega) hi
  rw [← hd0] at hq0
  unfold V Acoef
  have z1 : (Nat.dist i (1 + r) = 0) ↔ (i = 1 + r) := by unfold Nat.dist; omega
  have z2 : ¬ Nat.dist i (1 + r) = 4 * m * (k' + 1) := by omega
  have z3 : ¬ Nat.dist i (1 + r) = 4 * m * (k' + 1) + 1 := by omega
  have z4 : (d0 = 4 * m) ↔ (i = 0 ∧ r = 2 * m - 1) := by omega
  rw [if_neg z2, if_neg z3]
  simp only [z1, z4]
  rw [← hs] at hq0 ⊢
  push_cast
  linear_combination hq0

section Kernel2
variable {R : Type*} [CommRing R]

theorem rows (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) (i : ℕ) (hi : i < 2 * m) :
    ∑ r ∈ Finset.range (2 * m), ((Acoef m k i r : ℤ) : R) * x (1 + r) = 0 := by
  have hM : 4 * m ≤ 4 * m * k := Nat.le_mul_of_pos_right _ hk
  rw [← first_rows m k hm3 hmo hk x hE i (by omega)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [A_formula m k i r hm3 hmo hk hi (Finset.mem_range.mp hr)]


end Kernel2

theorem sgn_pair (m a : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) :
    sgn ((a + 1) % m) + sgn (a % m) = if (a + 1) % m = 0 then 2 else 0 := by
  have hm : 0 < m := by omega
  have hlt := Nat.mod_lt a hm
  have e : (a + 1) % m = (a % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
  rw [e]
  rcases Nat.lt_or_ge (a % m + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
    unfold sgn; split_ifs <;> omega
  · have h' : a % m + 1 = m := by omega
    rw [h', Nat.mod_self, if_pos rfl]
    unfold sgn; split_ifs <;> omega

theorem modzero (m x : ℕ) (hm : 0 < m) (h0 : 0 < x) (h4 : x ≤ 4 * m) :
    x % m = 0 ↔ (x = m ∨ x = 2 * m ∨ x = 3 * m ∨ x = 4 * m) := by
  constructor
  · intro h
    have hd := Nat.div_add_mod x m
    rw [h, add_zero] at hd
    have hq : x / m ≤ 4 := Nat.div_le_of_le_mul (by linarith)
    generalize x / m = q at hd hq
    interval_cases q <;> omega
  · rintro (h | h | h | h) <;> subst h <;> simp

theorem Acoef_pair (m k i r : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hi : i + 1 < 2 * m)
    (hr : r < 2 * m) :
    Acoef m k i r + Acoef m k (i + 1) r =
      -4 * (k : ℤ) * (if (1 + r + 2 * m - i) % m = 0 then 1 else 0)
      + (if i = 1 + r then 1 else 0) + (if i + 1 = 1 + r then 1 else 0)
      + (if i = 1 + r + m then 2 else 0) + (if i + 1 = 1 + r + m then 2 else 0)
      - (if i = 0 ∧ r = 2 * m - 1 then 1 else 0)
      - (if i + 1 = 0 ∧ r = 2 * m - 1 then 1 else 0) := by
  have hs := sgn_pair m (1 + r + 2 * m - (i + 1)) hm3 hmo
  have e : 1 + r + 2 * m - (i + 1) + 1 = 1 + r + 2 * m - i := by omega
  rw [e] at hs
  have hs' : -2 * (k : ℤ) * sgn ((1 + r + 2 * m - i) % m)
      + -2 * (k : ℤ) * sgn ((1 + r + 2 * m - (i + 1)) % m)
      = -4 * (k : ℤ) * (if (1 + r + 2 * m - i) % m = 0 then 1 else 0) := by
    have : -2 * (k : ℤ) * sgn ((1 + r + 2 * m - i) % m)
      + -2 * (k : ℤ) * sgn ((1 + r + 2 * m - (i + 1)) % m)
      = -2 * (k : ℤ) * (sgn ((1 + r + 2 * m - i) % m) + sgn ((1 + r + 2 * m - (i + 1)) % m)) := by
      ring
    rw [this, hs]; split_ifs <;> ring
  unfold Acoef
  linear_combination hs'

/-- `[r = a]` as an integer. -/
private abbrev ind (r a : ℕ) : ℤ := if r = a then 1 else 0

theorem coef_P0 (m k r : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hr : r < 2 * m) :
    Acoef m k 0 r + Acoef m k (0 + 1) r
      = 1 * ind r 0 + (-4 * (k : ℤ)) * ind r (m - 1) + (-4 * (k : ℤ) - 1) * ind r (2 * m - 1) := by
  rw [Acoef_pair m k 0 r hm3 hmo (by omega) hr]
  simp only [modzero m (1 + r + 2 * m - 0) (by omega) (by omega) (by omega)]
  unfold ind
  by_cases h1 : r = 0 <;> by_cases h2 : r = m - 1 <;> by_cases h3 : r = 2 * m - 1 <;>
    simp (disch := omega) only [if_pos, if_neg, true_and, and_true] <;> ring_nf <;> omega

theorem coef_Plow (m k i r : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ m)
    (hr : r < 2 * m) :
    Acoef m k i r + Acoef m k (i + 1) r
      = (1 - 4 * (k : ℤ)) * ind r (i - 1) + 1 * ind r i + (-4 * (k : ℤ)) * ind r (i + m - 1) := by
  rw [Acoef_pair m k i r hm3 hmo (by omega) hr]
  simp only [modzero m (1 + r + 2 * m - i) (by omega) (by omega) (by omega)]
  unfold ind
  by_cases h1 : r = i - 1 <;> by_cases h2 : r = i <;> by_cases h3 : r = i + m - 1 <;>
    simp (disch := omega) only [if_pos, if_neg, true_and, and_true] <;> ring_nf <;> omega

theorem coef_Pm (m k r : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hr : r < 2 * m) :
    Acoef m k m r + Acoef m k (m + 1) r
      = (1 - 4 * (k : ℤ)) * ind r (m - 1) + 1 * ind r m + (-4 * (k : ℤ)) * ind r (2 * m - 1)
        + 2 * ind r 0 := by
  rw [Acoef_pair m k m r hm3 hmo (by omega) hr]
  simp only [modzero m (1 + r + 2 * m - m) (by omega) (by omega) (by omega)]
  unfold ind
  by_cases h1 : r = m - 1 <;> by_cases h2 : r = m <;> by_cases h3 : r = 2 * m - 1 <;>
    by_cases h4 : r = 0 <;>
    simp (disch := omega) only [if_pos, if_neg, true_and, and_true] <;> ring_nf <;> omega

theorem coef_Phigh (m k i r : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hi1 : m + 1 ≤ i)
    (hi2 : i + 2 ≤ 2 * m) (hr : r < 2 * m) :
    Acoef m k i r + Acoef m k (i + 1) r
      = (2 - 4 * (k : ℤ)) * ind r (i - m - 1) + 2 * ind r (i - m)
        + (1 - 4 * (k : ℤ)) * ind r (i - 1) + 1 * ind r i := by
  rw [Acoef_pair m k i r hm3 hmo (by omega) hr]
  simp only [modzero m (1 + r + 2 * m - i) (by omega) (by omega) (by omega)]
  unfold ind
  by_cases h1 : r = i - m - 1 <;> by_cases h2 : r = i - m <;> by_cases h3 : r = i - 1 <;>
    by_cases h4 : r = i <;>
    simp (disch := omega) only [if_pos, if_neg, true_and, and_true] <;> ring_nf <;> omega

theorem coef_E0 (m k r : ℕ) (hm3 : 3 ≤ m) (hr : r < 2 * m) :
    Acoef m k 0 r = -2 * (k : ℤ) * sgn ((1 + r) % m) + (-1) * ind r (2 * m - 1) := by
  unfold Acoef ind
  have e : (1 + r + 2 * m - 0) % m = (1 + r) % m := by
    rw [show 1 + r + 2 * m - 0 = (1 + r) + m * 2 by omega, Nat.add_mul_mod_self_left]
  rw [e, if_neg (by omega), if_neg (by omega)]
  by_cases h : r = 2 * m - 1 <;> simp [h] <;> ring

section Kernel3
variable {R : Type*} [CommRing R]

theorem sum_ind3 (L a b c : ℕ) (ha : a < L) (hb : b < L) (hc : c < L) (α β γ : ℤ)
    (f : ℕ → R) (coef : ℕ → ℤ)
    (hcoef : ∀ r < L, coef r = α * ind r a + β * ind r b + γ * ind r c) :
    ∑ r ∈ Finset.range L, (coef r : R) * f r = α * f a + β * f b + γ * f c := by
  rw [Finset.sum_congr rfl (g := fun r => (α : R) * (if r = a then f r else 0)
      + (β : R) * (if r = b then f r else 0) + (γ : R) * (if r = c then f r else 0))]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_range, ha, hb, hc, if_true]
  · intro r hr
    rw [hcoef r (Finset.mem_range.mp hr)]
    unfold ind
    push_cast
    split_ifs <;> ring

theorem sum_ind4 (L a b c d : ℕ) (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L)
    (α β γ δ : ℤ) (f : ℕ → R) (coef : ℕ → ℤ)
    (hcoef : ∀ r < L, coef r = α * ind r a + β * ind r b + γ * ind r c + δ * ind r d) :
    ∑ r ∈ Finset.range L, (coef r : R) * f r = α * f a + β * f b + γ * f c + δ * f d := by
  rw [Finset.sum_congr rfl (g := fun r => (α : R) * (if r = a then f r else 0)
      + (β : R) * (if r = b then f r else 0) + (γ : R) * (if r = c then f r else 0)
      + (δ : R) * (if r = d then f r else 0))]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_range, ha, hb, hc, hd, if_true]
  · intro r hr
    rw [hcoef r (Finset.mem_range.mp hr)]
    unfold ind
    push_cast
    split_ifs <;> ring

theorem rows_pair (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) (i : ℕ) (hi : i + 1 < 2 * m) :
    ∑ r ∈ Finset.range (2 * m), ((Acoef m k i r + Acoef m k (i + 1) r : ℤ) : R) * x (1 + r) = 0 := by
  have h1 := rows m k hm3 hmo hk x hE i (by omega)
  have h2 := rows m k hm3 hmo hk x hE (i + 1) hi
  rw [← add_zero (0 : R)]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  push_cast; ring

/-- The sparse and dense equations on `x 1, …, x (2m)`. -/
theorem eqs (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) :
    (x 1 - 4 * (k : R) * x m - (4 * (k : R) + 1) * x (2 * m) = 0) ∧
    (∀ i, 1 ≤ i → i + 1 ≤ m →
      (1 - 4 * (k : R)) * x i + x (i + 1) - 4 * (k : R) * x (i + m) = 0) ∧
    ((1 - 4 * (k : R)) * x m + x (m + 1) - 4 * (k : R) * x (2 * m) + 2 * x 1 = 0) ∧
    (∀ i, m + 1 ≤ i → i + 2 ≤ 2 * m →
      (2 - 4 * (k : R)) * x (i - m) + 2 * x (i - m + 1) + (1 - 4 * (k : R)) * x i
        + x (i + 1) = 0) ∧
    (-2 * (k : R) * ∑ r ∈ Finset.range (2 * m), ((sgn ((1 + r) % m) : ℤ) : R) * x (1 + r)
      - x (2 * m) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := rows_pair m k hm3 hmo hk x hE 0 (by omega)
    rw [sum_ind3 (2 * m) 0 (m - 1) (2 * m - 1) (by omega) (by omega) (by omega) _ _ _
      (fun r => x (1 + r)) _ (fun r hr => coef_P0 m k r hm3 hmo hr)] at h
    rw [show 1 + (m - 1) = m by omega, show 1 + (2 * m - 1) = 2 * m by omega] at h
    push_cast at h
    linear_combination h
  · intro i hi1 hi2
    have h := rows_pair m k hm3 hmo hk x hE i (by omega)
    rw [sum_ind3 (2 * m) (i - 1) i (i + m - 1) (by omega) (by omega) (by omega) _ _ _
      (fun r => x (1 + r)) _ (fun r hr => coef_Plow m k i r hm3 hmo hi1 hi2 hr)] at h
    rw [show 1 + (i - 1) = i by omega, show 1 + (i + m - 1) = i + m by omega,
      show 1 + i = i + 1 by ring] at h
    push_cast at h
    linear_combination h
  · have h := rows_pair m k hm3 hmo hk x hE m (by omega)
    rw [sum_ind4 (2 * m) (m - 1) m (2 * m - 1) 0 (by omega) (by omega) (by omega) (by omega)
      _ _ _ _ (fun r => x (1 + r)) _ (fun r hr => coef_Pm m k r hm3 hmo hr)] at h
    rw [show 1 + (m - 1) = m by omega, show 1 + (2 * m - 1) = 2 * m by omega,
      show 1 + m = m + 1 by ring, show 1 + 0 = 1 by rfl] at h
    push_cast at h
    linear_combination h
  · intro i hi1 hi2
    have h := rows_pair m k hm3 hmo hk x hE i (by omega)
    rw [sum_ind4 (2 * m) (i - m - 1) (i - m) (i - 1) i (by omega) (by omega) (by omega)
      (by omega) _ _ _ _ (fun r => x (1 + r)) _
      (fun r hr => coef_Phigh m k i r hm3 hmo hi1 hi2 hr)] at h
    rw [show 1 + (i - m - 1) = i - m by omega, show 1 + (i - m) = i - m + 1 by ring,
      show 1 + (i - 1) = i by omega, show 1 + i = i + 1 by ring] at h
    push_cast at h
    linear_combination h
  · have h := rows m k hm3 hmo hk x hE 0 (by omega)
    rw [Finset.sum_congr rfl (g := fun r => -2 * (k : R) * (((sgn ((1 + r) % m) : ℤ) : R) * x (1 + r))
        + (-1) * (if r = 2 * m - 1 then x (1 + r) else 0))] at h
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr (by omega)), show 1 + (2 * m - 1) = 2 * m by omega] at h
      linear_combination h
    · intro r hr
      rw [coef_E0 m k r hm3 (Finset.mem_range.mp hr)]
      unfold ind
      push_cast
      split_ifs <;> ring

end Kernel3

section Kernel4
variable {R : Type*} [CommRing R]

theorem sgn_cast (r : ℕ) : ((sgn r : ℤ) : R) = (-1) ^ r := by
  unfold sgn
  rcases Nat.even_or_odd r with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]; simp
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]; simp

/-- Closed form on the first half. -/
private def F1 (x : ℕ → R) (e : ℕ) : R := (-1) ^ e * ((1 - (e : R)) * x 1 - (e : R) * x 2)

/-- Closed form on the second half. -/
private def F2 (x : ℕ → R) (m j : ℕ) : R := (-1) ^ j * (x (m + 1) + (j : R) * (x 1 + x 2))

theorem closed1 (m : ℕ) (x : ℕ → R)
    (hu : ∀ t, t + 3 ≤ m → x (t + 1) + 2 * x (t + 2) + x (t + 3) = 0) :
    ∀ e, e + 1 ≤ m → x (e + 1) = F1 x e := by
  have pair : ∀ e, e + 2 ≤ m → x (e + 1) = F1 x e ∧ x (e + 2) = F1 x (e + 1) := by
    intro e
    induction e with
    | zero => intro _; unfold F1; constructor <;> simp
    | succ e ih =>
      intro he
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by rw [show e + 1 + 1 = e + 2 by ring]; exact h2, ?_⟩
      have h3 := hu e (by omega)
      rw [show e + 1 + 2 = e + 3 by ring]
      unfold F1 at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      linear_combination h3 - h1 - 2 * h2
  intro e he
  rcases Nat.lt_or_ge (e + 1) m with h | h
  · exact (pair e (by omega)).1
  · rcases e with _ | e'
    · unfold F1; simp
    · have := (pair e' (by omega)).2
      rw [show e' + 1 + 1 = e' + 2 by ring]; exact this

theorem closed2 (m : ℕ) (x : ℕ → R)
    (h1 : ∀ e, e + 1 ≤ m → x (e + 1) = F1 x e)
    (hf : ∀ t, t + 3 ≤ m → x (t + 1) + x (t + 2) + x (t + 1 + m) + x (t + 2 + m) = 0) :
    ∀ j, j + 2 ≤ m → x (m + 1 + j) = F2 x m j := by
  intro j
  induction j with
  | zero => intro _; unfold F2; simp
  | succ j ih =>
    intro hj
    have f := hf j (by omega)
    have c1 := h1 j (by omega)
    have c2 := h1 (j + 1) (by omega)
    have ih' := ih (by omega)
    rw [show j + 1 + 1 = j + 2 by ring] at c2
    rw [show m + 1 + j = j + 1 + m by ring] at ih'
    rw [show m + 1 + (j + 1) = j + 2 + m by ring]
    unfold F1 at c1 c2
    unfold F2 at ih' ⊢
    push_cast at c1 c2 ih' ⊢
    linear_combination f - c1 - c2 - ih'

theorem negpow_sq (r : ℕ) : ((-1 : R) ^ r) * (-1) ^ r = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem sum_S (m : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (x : ℕ → R)
    (h1 : ∀ e, e + 1 ≤ m → x (e + 1) = F1 x e)
    (h2 : ∀ j, j + 2 ≤ m → x (m + 1 + j) = F2 x m j) :
    ∑ r ∈ Finset.range (2 * m), ((sgn ((1 + r) % m) : ℤ) : R) * x (1 + r)
      = (3 - 2 * (m : R)) * x 1 - ((m : R) - 1) * x 2 - ((m : R) - 1) * x (m + 1)
        + x (2 * m) := by
  have hm : 0 < m := by omega
  rw [show Finset.range (2 * m) = Finset.range (((m - 1) + 1) + ((m - 1) + 1)) by
      congr 1; omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have pw : ∀ r ∈ Finset.range (m - 1),
      ((sgn ((1 + r) % m) : ℤ) : R) * x (1 + r)
        + ((sgn ((1 + (m - 1 + 1 + r)) % m) : ℤ) : R) * x (1 + (m - 1 + 1 + r))
      = -x 1 - x (m + 1) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have ea : (1 + r) % m = 1 + r := Nat.mod_eq_of_lt (by omega)
    have eb : (1 + (m - 1 + 1 + r)) % m = 1 + r := by
      rw [show 1 + (m - 1 + 1 + r) = (1 + r) + m by omega, Nat.add_mod_right, ea]
    rw [ea, eb, sgn_cast, show 1 + r = r + 1 by ring, h1 r (by omega),
      show 1 + (m - 1 + 1 + r) = m + 1 + r by omega, h2 r (by omega)]
    unfold F1 F2
    have hs := negpow_sq (R := R) r
    rw [pow_succ]
    linear_combination (-(x 1 + x (m + 1))) * hs
  rw [← add_assoc, add_assoc (∑ x ∈ _, _), add_comm (((sgn _ : ℤ) : R) * _),
    ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl pw]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have em : (1 + (m - 1)) % m = 0 := by rw [show 1 + (m - 1) = m by omega, Nat.mod_self]
  have el : (1 + (m - 1 + 1 + (m - 1))) % m = 0 := by
    rw [show 1 + (m - 1 + 1 + (m - 1)) = 0 + m * 2 by omega, Nat.add_mul_mod_self_left]; rfl
  rw [em, el, show 1 + (m - 1 + 1 + (m - 1)) = 2 * m by omega, show 1 + (m - 1) = (m - 1) + 1 by omega,
    h1 (m - 1) (by omega)]
  unfold F1 sgn
  have hp : ((-1 : R)) ^ (m - 1) = 1 := by
    rw [show m - 1 = 2 * (m / 2) by omega, pow_mul]; simp
  rw [hp, Nat.cast_sub (by omega : 1 ≤ m)]
  simp
  ring

/-- The kernel is trivial on `[1, 2m]`. -/
theorem half_zero (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) : ∀ r < 2 * m, x (1 + r) = 0 := by
  obtain ⟨P0, Plow, Pm, Phigh, EC0⟩ := eqs m k hm3 hmo hk x hE
  have hf : ∀ t, t + 3 ≤ m → x (t + 1) + x (t + 2) + x (t + 1 + m) + x (t + 2 + m) = 0 := by
    intro t ht
    have a := Plow (t + 1) (by omega) (by omega)
    have b := Phigh (t + 1 + m) (by omega) (by omega)
    rw [show t + 1 + m - m = t + 1 by omega, show t + 1 + 1 = t + 2 by ring,
      show t + 1 + m + 1 = t + 2 + m by ring] at b
    rw [show t + 1 + 1 = t + 2 by ring] at a
    linear_combination b - a
  have hu : ∀ t, t + 3 ≤ m → x (t + 1) + 2 * x (t + 2) + x (t + 3) = 0 := by
    intro t ht
    have a := Plow (t + 1) (by omega) (by omega)
    have b := Plow (t + 2) (by omega) (by omega)
    have f := hf t ht
    rw [show t + 1 + 1 = t + 2 by ring] at a
    rw [show t + 2 + 1 = t + 3 by ring] at b
    linear_combination a + b + 4 * (k : R) * f
  have c1 := closed1 m x hu
  have c2 := closed2 m x c1 hf
  have hS := sum_S m hm3 hmo x c1 c2
  have hxm : x m = (2 - (m : R)) * x 1 - ((m : R) - 1) * x 2 := by
    have := c1 (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    rw [this]; unfold F1
    have hp : ((-1 : R)) ^ (m - 1) = 1 := by
      rw [show m - 1 = 2 * (m / 2) by omega, pow_mul]; simp
    rw [hp, Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring
  have g0 := Plow 1 le_rfl (by omega)
  rw [show (1 : ℕ) + 1 = 2 by rfl, show 1 + m = m + 1 by ring] at g0
  rw [hxm] at P0 Pm
  rw [hS] at EC0
  set K : R := (k : R)
  set M : R := (m : R)
  have y1 : x 1 = 0 := by
    linear_combination (4*K - 6*M*K + 2*M^2*K) * g0 + (1 + 6*K - 4*M*K) * P0
      + (-2*K + 2*M*K) * Pm + (-1 - 8*K + 4*M*K) * EC0
  have y2 : x 2 = 0 := by
    linear_combination (1 - 8*K + 10*M*K - 2*M^2*K) * g0 + (-1 - 14*K + 4*M*K) * P0
      + (6*K - 2*M*K) * Pm + (1 + 16*K - 4*M*K) * EC0
  have y3 : x (m + 1) = 0 := by
    linear_combination (-1 - 4*K + M + 6*M*K - 2*M^2*K) * g0 + (-3 - 6*K + 4*M*K) * P0
      + (1 + 2*K - 2*M*K) * Pm + (3 + 8*K - 4*M*K) * EC0
  have y4 : x (2 * m) = 0 := by
    linear_combination (-2*M*K + 2*M^2*K) * g0 + (2*K - 4*M*K) * P0
      + (-2*K + 2*M*K) * Pm + (-1 + 4*M*K) * EC0
  intro r hr
  rcases Nat.lt_or_ge r m with h | h
  · rw [add_comm, c1 r (by omega)]; unfold F1; rw [y1, y2]; ring
  rcases Nat.lt_or_ge r (2 * m - 1) with h' | h'
  · rw [show 1 + r = m + 1 + (r - m) by omega, c2 (r - m) (by omega)]
    unfold F2; rw [y1, y2, y3]; ring
  · rw [show 1 + r = 2 * m by omega, y4]

/-- The kernel is trivial. -/
theorem kernel_zero (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (x : ℕ → R)
    (hE : KerEq m k x) : ∀ j ≤ 4 * m * k + 1, x j = 0 := by
  obtain ⟨h0, hN, hfold⟩ := fold m k hm3 hmo hk x hE
  have hh := half_zero m k hm3 hmo hk x hE
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact h0
  rcases Nat.lt_or_ge j (4 * m * k + 1) with h | h
  · have hm : 0 < 2 * m := by omega
    have hd := Nat.mod_add_div (j - 1) (2 * m)
    have hr : (j - 1) % (2 * m) < 2 * m := Nat.mod_lt _ hm
    have hq : (j - 1) / (2 * m) < 2 * k := by
      apply Nat.div_lt_of_lt_mul
      have : 2 * m * (2 * k) = 4 * m * k := by ring
      omega
    generalize (j - 1) % (2 * m) = r at hd hr
    generalize (j - 1) / (2 * m) = q at hd hq
    rw [show j = 1 + r + 2 * m * q by omega, hfold r q hr hq, hh r hr, mul_zero]
  · rw [show j = 4 * m * k + 1 by omega]; exact hN

end Kernel4

section Perm

theorem V_zero (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k) : V m k 0 = 1 := by
  have : 4 * m ≤ 4 * m * k := Nat.le_mul_of_pos_right _ hk
  unfold V; rw [Vl_zero, if_pos rfl, if_neg (by omega), if_neg (by omega)]; ring

theorem V_top (m k : ℕ) (hm3 : 3 ≤ m) : V m k (4 * m * k + 1) = 4 * k := by
  have hv : Vl m k (4 * m * k + 1) = 4 * k + 1 := by
    rw [show 4 * m * k + 1 = 1 + m * (4 * k) by ring, Vl_add_mul m k 1 (4 * k) (by omega),
      Vl_small m k 1 (by omega) (by omega), Nat.mod_eq_of_lt (by omega : 1 < m)]
    simp [sgn]; ring
  unfold V; rw [hv, if_neg (by omega), if_neg (by omega), if_pos rfl]; ring

theorem V_mid (m k : ℕ) (hm3 : 3 ≤ m) (hk : 1 ≤ k) : V m k (4 * m * k) = 4 * k + 1 := by
  have : 4 * m ≤ 4 * m * k := Nat.le_mul_of_pos_right _ hk
  have hv : Vl m k (4 * m * k) = 4 * k := by
    rw [show 4 * m * k = 0 + m * (4 * k) by ring, Vl_add_mul m k 0 (4 * k) (by omega), Vl_zero]
    simp [sgn]
  unfold V; rw [hv, if_neg (by omega), if_pos rfl, if_neg (by omega)]; ring

theorem prod_bound (m k q : ℕ) (hq : q < 4 * k) : m * q + m ≤ 4 * m * k := by
  have := Nat.mul_le_mul_left m (show q + 1 ≤ 4 * k by omega)
  have e : m * (4 * k) = 4 * m * k := by ring
  rw [mul_add, mul_one] at this; omega

theorem V_low (m k q : ℕ) (hm3 : 3 ≤ m) (hq1 : 1 ≤ q) (hq : q < 4 * k) :
    V m k (m * q) = q := by
  have hb := prod_bound m k q hq
  have hp : m ≤ m * q := Nat.le_mul_of_pos_right _ hq1
  unfold V
  rw [show m * q = 0 + m * q by ring, Vl_add_mul m k 0 q (by omega), Vl_zero,
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp [sgn]

theorem V_odd (m k r q : ℕ) (hm3 : 3 ≤ m) (hro : r % 2 = 1) (hr : r < m) (hq : q < 4 * k) :
    V m k (r + m * q) = 4 * (k : ℤ) * ((r : ℤ) + 1) + 1 - q := by
  have hb := prod_bound m k q hq
  unfold V
  rw [Vl_add_mul m k r q (by omega), Nat.mod_eq_of_lt hr, Vl_small m k r (by omega) hr,
    if_pos hro, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [sgn, show ¬ r % 2 = 0 by omega, if_false]
  ring

theorem V_even (m k r q : ℕ) (hm3 : 3 ≤ m) (hr2 : 2 ≤ r) (hre : r % 2 = 0) (hr : r < m)
    (hq : q < 4 * k) :
    V m k (r + m * q) = 4 * (k : ℤ) * ((m : ℤ) + 1 - r) + 2 + q := by
  have hb := prod_bound m k q hq
  unfold V
  rw [Vl_add_mul m k r q (by omega), Nat.mod_eq_of_lt hr, Vl_small m k r (by omega) hr,
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [sgn, hre, if_true]
  ring

theorem V_bounds (m k d : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (h1 : 1 ≤ d)
    (h2 : d ≤ 4 * m * k + 1) : 1 ≤ V m k d ∧ V m k d ≤ 4 * m * k + 1 := by
  have hm : 0 < m := by omega
  rcases Nat.lt_or_ge d (4 * m * k) with hlt | hge
  swap
  · rcases Nat.lt_or_ge d (4 * m * k + 1) with h | h
    · rw [show d = 4 * m * k by omega, V_mid m k hm3 hk]
      have : (4 : ℤ) * k ≤ 4 * m * k := by
        have := Nat.mul_le_mul_right k (show 4 ≤ 4 * m by omega); exact_mod_cast this
      constructor <;> push_cast <;> linarith
    · rw [show d = 4 * m * k + 1 by omega, V_top m k hm3]
      have : (4 : ℤ) * k ≤ 4 * m * k := by
        have := Nat.mul_le_mul_right k (show 4 ≤ 4 * m by omega); exact_mod_cast this
      constructor <;> push_cast <;> linarith
  have hd := Nat.mod_add_div d m
  have hr := Nat.mod_lt d hm
  generalize d % m = r at hd hr
  generalize d / m = q at hd
  subst hd
  have hq : q < 4 * k := by
    by_contra hc
    have := Nat.mul_le_mul_left m (show 4 * k ≤ q by omega)
    have e : m * (4 * k) = 4 * m * k := by ring
    omega
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hqz : (q : ℤ) < 4 * k := by exact_mod_cast hq
  have hmz : (3 : ℤ) ≤ m := by exact_mod_cast hm3
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at h1
      · exact h
    rw [zero_add, V_low m k q hm3 hq1 hq]
    constructor
    · exact_mod_cast hq1
    · push_cast; nlinarith
  rcases Nat.even_or_odd r with he | ho
  · have hre : r % 2 = 0 := Nat.even_iff.mp he
    rw [V_even m k r q hm3 (by omega) hre hr hq]
    have hrz : (2 : ℤ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have hrm : (r : ℤ) + 1 ≤ m := by exact_mod_cast (show r + 1 ≤ m by omega)
    constructor
    · nlinarith
    · push_cast; nlinarith
  · have hro : r % 2 = 1 := Nat.odd_iff.mp ho
    rw [V_odd m k r q hm3 hro hr hq]
    have hrz : (1 : ℤ) ≤ r := by exact_mod_cast hr0
    have hrm : (r : ℤ) + 2 ≤ m := by exact_mod_cast (show r + 2 ≤ m by omega)
    constructor
    · nlinarith
    · push_cast; nlinarith

theorem V_surj (m k v : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) (h1 : 1 ≤ v)
    (h2 : v ≤ 4 * m * k + 1) : ∃ d, 1 ≤ d ∧ d ≤ 4 * m * k + 1 ∧ V m k d = v := by
  have hm : 0 < m := by omega
  have hK : 0 < 4 * k := by omega
  rcases Nat.lt_or_ge v (4 * k) with hv | hv
  · refine ⟨m * v, ?_, ?_, V_low m k v hm3 h1 hv⟩
    · exact Nat.le_mul_of_pos_left _ hm |>.trans' h1 |> fun _ => Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
    · have := prod_bound m k v hv; omega
  rcases Nat.lt_or_ge v (4 * k + 2) with hv' | hv'
  · rcases Nat.lt_or_ge v (4 * k + 1) with hv'' | hv''
    · refine ⟨4 * m * k + 1, by omega, le_rfl, ?_⟩
      rw [V_top m k hm3, show v = 4 * k by omega]; push_cast; ring
    · have : 4 * m ≤ 4 * m * k := Nat.le_mul_of_pos_right _ hk
      refine ⟨4 * m * k, by omega, by omega, ?_⟩
      rw [V_mid m k hm3 hk, show v = 4 * k + 1 by omega]; push_cast; ring
  -- v ≥ 4k + 2
  have hd := Nat.div_add_mod (v - 2) (4 * k)
  have ho := Nat.mod_lt (v - 2) hK
  generalize (v - 2) % (4 * k) = o at hd ho
  generalize (v - 2) / (4 * k) = b at hd
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at hd; omega
    · exact h
  have hbm : b + 1 ≤ m := by
    by_contra hc
    have := Nat.mul_le_mul_left (4 * k) (show m ≤ b by omega)
    have e : 4 * k * m = 4 * m * k := by ring
    omega
  have hvz : (v : ℤ) = 4 * k * b + o + 2 := by
    have : v = 4 * k * b + o + 2 := by omega
    rw [this]; push_cast; ring
  rcases Nat.even_or_odd b with he | hodd
  · have hbe : b % 2 = 0 := Nat.even_iff.mp he
    refine ⟨(m + 1 - b) + m * o, ?_, ?_, ?_⟩
    · omega
    · have := prod_bound m k o ho; omega
    · rw [V_even m k (m + 1 - b) o hm3 (by omega) (by omega) (by omega) ho, hvz]
      have : ((m + 1 - b : ℕ) : ℤ) = (m : ℤ) + 1 - b := by omega
      rw [this]; ring
  · have hbo : b % 2 = 1 := Nat.odd_iff.mp hodd
    refine ⟨b + m * (4 * k - 1 - o), ?_, ?_, ?_⟩
    · omega
    · have := prod_bound m k (4 * k - 1 - o) (by omega); omega
    · rw [V_odd m k b (4 * k - 1 - o) hm3 hbo (by omega) (by omega), hvz]
      have : ((4 * k - 1 - o : ℕ) : ℤ) = 4 * (k : ℤ) - 1 - o := by omega
      rw [this]; ring

/-- The permutation: `σ (d - 1) = V d - 1`. -/
private def sigF (m k n : ℕ) (e : Fin (n - 1)) : Fin (n - 1) :=
  ⟨((V m k (e.val + 1)).toNat - 1) % (n - 1), Nat.mod_lt _ (by have := e.isLt; omega)⟩

theorem sigF_val (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k)
    (e : Fin (4 * m * k + 2 - 1)) :
    (((sigF m k (4 * m * k + 2) e).val : ℕ) : ℤ) + 1 = V m k (e.val + 1) := by
  have he := e.isLt
  obtain ⟨b1, b2⟩ := V_bounds m k (e.val + 1) hm3 hmo hk (by omega) (by omega)
  have link : (((4 * m : ℕ) : ℤ) * (k : ℤ)) = 4 * (m : ℤ) * k := by push_cast; ring
  unfold sigF
  simp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem sigF_bij (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) :
    Function.Bijective (sigF m k (4 * m * k + 2)) := by
  have hs : Function.Surjective (sigF m k (4 * m * k + 2)) := by
    intro t
    have ht := t.isLt
    obtain ⟨d, hd1, hd2, hdv⟩ := V_surj m k (t.val + 1) hm3 hmo hk (by omega) (by omega)
    refine ⟨⟨d - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have := sigF_val m k hm3 hmo hk ⟨d - 1, by omega⟩
    simp only [show d - 1 + 1 = d by omega, hdv] at this
    push_cast at this
    omega
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

/-- The witness permutation. -/
private noncomputable def sigma (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) :
    Equiv.Perm (Fin (4 * m * k + 2 - 1)) :=
  Equiv.ofBijective _ (sigF_bij m k hm3 hmo hk)

theorem toep_sigma (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) :
    OMA.S_oeis_a374242.toep (n := 4 * m * k + 2) (sigma m k hm3 hmo hk)
      = Matrix.of (fun i j : Fin (4 * m * k + 2) => V m k (Nat.dist i.val j.val)) := by
  ext i j
  have hdist : Int.natAbs ((i.val : ℤ) - j.val) = Nat.dist i.val j.val := by
    rcases le_total i.val j.val with hij | hji
    · rw [Int.natAbs_natCast_sub_natCast_of_le hij, Nat.dist_eq_sub_of_le hij]
    · rw [Int.natAbs_natCast_sub_natCast_of_ge hji, Nat.dist_eq_sub_of_le_right hji]
  have hb : Nat.dist i.val j.val < 4 * m * k + 2 := by
    have := i.isLt; have := j.isLt; unfold Nat.dist; omega
  simp only [OMA.S_oeis_a374242.toep, Matrix.of_apply, hdist]
  split_ifs with h0 h1
  · rw [h0, V_zero m k (by omega) hk]
  · have := sigF_val m k hm3 hmo hk ⟨Nat.dist i.val j.val - 1, h1⟩
    simp only [show Nat.dist i.val j.val - 1 + 1 = Nat.dist i.val j.val by omega] at this
    rw [← this]
    rfl
  · exfalso; omega

/-- A determinant all of whose reductions modulo primes have trivial kernel is a unit
(the argument of `unit_of_prime_kernel` in the merged reduction R1). -/
theorem unit_of_prime_kernel' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (x : Fin n → ZMod p),
      (A.map (Int.castRingHom (ZMod p))).mulVec x = 0 → x = 0) : A.det.natAbs = 1 := by
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  let _ : Fact p.Prime := ⟨hp⟩
  have hi : (p : ℤ) ∣ A.det := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have hz : (A.det : ZMod p) = 0 := (CharP.intCast_eq_zero_iff (ZMod p) p A.det).mpr hi
  have hm : (A.map (Int.castRingHom (ZMod p))).det = 0 := by
    exact ((Int.castRingHom (ZMod p)).map_det A).symm.trans hz
  obtain ⟨x, hx, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  exact hx (hinj p x h0)

/-- **The family.** For odd `m ≥ 3` and `k ≥ 1` there is a permutation with determinant `± 1`
at `n = 4mk + 2`. -/
theorem family (m k : ℕ) (hm3 : 3 ≤ m) (hmo : m % 2 = 1) (hk : 1 ≤ k) :
    ∃ σ : Equiv.Perm (Fin (4 * m * k + 2 - 1)),
      (OMA.S_oeis_a374242.toep (n := 4 * m * k + 2) σ).det.natAbs = 1 := by
  refine ⟨sigma m k hm3 hmo hk, ?_⟩
  rw [toep_sigma m k hm3 hmo hk]
  apply unit_of_prime_kernel'
  intro p _ v hv
  let X : ℕ → ZMod p := fun j => if h : j < 4 * m * k + 2 then v ⟨j, h⟩ else 0
  have hE : KerEq m k X := by
    intro i hi
    have h := congrFun hv ⟨i, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Pi.zero_apply] at h
    rw [← h, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [X, j.isLt]
  have hz := kernel_zero m k hm3 hmo hk X hE
  funext j
  have := hz j.val (by have := j.isLt; omega)
  simpa [X, j.isLt] using this

end Perm
end OddFold

namespace OMA.R_oeis_a374242_R1_H2_R2
open OMA.S_oeis_a374242

/-- Unit determinants in every dimension `4mk+2` with `m` odd and at least three. -/
theorem unit_family (n m k : ℕ) (hn : n = 4 * m * k + 2) (hm3 : 3 ≤ m) (hmo : m % 2 = 1)
    (hk : 1 ≤ k) : ∃ σ : Equiv.Perm (Fin (n - 1)), (toep (n := n) σ).det.natAbs = 1 := by
  subst hn
  exact OddFold.family m k hm3 hmo hk

/-- Dimensions `4^b + 2` with `b ≥ 2`, where `n - 2` is an even power of two. -/
def H1 : Prop := ∀ n : ℕ, (∃ b : ℕ, 2 ≤ b ∧ n = 4 ^ b + 2) →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

/-- Dimensions `2 * 4^b + 2` with `b ≥ 2`, where `n - 2` is an odd power of two. -/
def H2 : Prop := ∀ n : ℕ, (∃ b : ℕ, 2 ≤ b ∧ n = 2 * 4 ^ b + 2) →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a374242_R1.H2 := by
  intro h1 h2 n hn hmod σ hσ
  obtain ⟨j, hj⟩ : ∃ j, n = 4 * j + 2 := ⟨n / 4, by omega⟩
  have hj0 : j ≠ 0 := by omega
  obtain ⟨s, m, hm, hjm⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  by_cases hm1 : m = 1
  · subst hm1
    have hs2 : 2 ≤ s := by
      by_contra hc
      interval_cases s <;> omega
    rcases Nat.even_or_odd s with ⟨c, hc⟩ | ⟨c, hc⟩
    · apply h1 n ⟨c + 1, by omega, ?_⟩ σ hσ
      rw [hj, hjm, hc, pow_succ, ← two_mul, pow_mul]
      norm_num
      ring
    · apply h2 n ⟨c + 1, by omega, ?_⟩ σ hσ
      rw [hj, hjm, hc, pow_succ, pow_succ, pow_mul]
      norm_num
      ring
  · have hm3 : 3 ≤ m := by
      have := Nat.odd_iff.mp hm
      omega
    obtain ⟨τ, hτ⟩ := unit_family n m (2 ^ s) (by rw [hj, hjm]; ring) hm3
      (Nat.odd_iff.mp hm) Nat.one_le_two_pow
    refine ⟨τ, ?_, ?_⟩ <;> rw [hτ]
    · decide
    · omega

end OMA.R_oeis_a374242_R1_H2_R2
