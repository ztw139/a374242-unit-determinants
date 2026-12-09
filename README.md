# Unit determinants for OEIS A374242 in every dimension 4mk + 2

[OEIS A374242](https://oeis.org/A374242): a(n) is the least nonzero |det| of an n × n symmetric
Toeplitz matrix with 1 on the main diagonal and the integers 1, 2, …, n−1 on the off-diagonals.
OEIS conjectures that all terms are odd.

**Result.** For every odd m ≥ 3 and every k ≥ 1, an explicit permutation of the off-diagonal values
gives a matrix with determinant ±1 (numerically always −1) in dimension n = 4mk + 2. Consequently:

> **a(n) = 1 for every n ≡ 2 (mod 4) that is not of the form 2^a + 2.**

The result is proved by hand in [`PROOF.md`](PROOF.md) and machine-checked in Lean 4 with
Mathlib ([`lean/A374242Unit.lean`](lean/A374242Unit.lean)). The Lean proof has no `sorry` and
uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

It is also submitted to [lefttosolve.com](https://lefttosolve.com/p/oeis-a374242) as reduction
`oeis-a374242.R1.H2.R2`
([pull request #233975](https://github.com/lefttosolve2/open-math-agents/pull/233975)). That
reduction settles the n ≡ 2 (mod 4) branch except n = 2^a + 2.

## Please check it

**Everyone is more than welcome to check this work, and independent checks are very much
appreciated.** In particular:

- Read [`PROOF.md`](PROOF.md) and look for gaps or unclear steps.
- Check that the Lean statements say what is claimed. The definition of `toep` is copied verbatim
  from the problem's Lean statement on lefttosolve, and `lean/Verify.lean` prints both theorems
  and their axioms.
- Rebuild the Lean proof and run the scripts (instructions below).
- Tell us whether this family, or this value of a(n), is already known.

Please open an [issue](../../issues) with anything you find: an error, a gap, a simplification, a
reference, or just "I checked X and it works". Every report helps.

## The construction

Put N = n − 1 = 4mk + 1 and group the distances 1, …, N by their residue modulo m. The residue
classes receive runs of consecutive values in the order

  0, 1, m−1, 3, m−3, 5, m−5, …, m−2, 2,

increasing along even residues and decreasing along odd ones. Finally, the values at distances N−1
and N are exchanged. For example, n = 22 (m = 5, k = 1) gives the off-diagonal values

  9, 18, 17, 10, 1, 8, 19, 16, 11, 2, 7, 20, 15, 12, 3, 6, 21, 14, 13, 5, 4

and det = −1. For m = 3 this is the 12t + 14 family found earlier by another lefttosolve
contributor (sunidhiashtekar, pull request #226071).

## Proof idea

The matrix T is shown to have trivial kernel over every commutative ring, hence over every 𝔽_p,
so no prime divides det T. The steps:

1. Stride-m second differences of the rows are almost unit vectors. This comes from the pairing
   of residues t and m−t, and it needs m odd.
2. This folds every coordinate of a kernel vector onto the first 2m coordinates, with alternating
   signs, and forces the two end coordinates to vanish.
3. Sums of adjacent folded rows are sparse, which gives two linear recurrences with closed forms.
4. What is left is a 4 × 4 system whose determinant is identically 1 as a polynomial in m and k.

## Verify it yourself

**Lean** (Lean 4.33.1 with Mathlib v4.33.1, pinned in `lean/lake-manifest.json`):

```sh
cd lean
lake exe cache get        # downloads the prebuilt Mathlib
lake build                # compiles A374242Unit.lean
lake env lean Verify.lean # prints the two main theorems and their axioms
```

The expected output of the last step:

```
'OddFold.family' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddFold.unit_of_not_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
OddFold.family : ∀ (m k : ℕ), 3 ≤ m → m % 2 = 1 → 1 ≤ k → ∃ σ, (OMA.S_oeis_a374242.toep σ).det.natAbs = 1
OddFold.unit_of_not_two_pow : ∀ (n : ℕ),
  3 ≤ n → n % 4 = 2 → (∀ (a : ℕ), n ≠ 2 ^ a + 2) → ∃ σ, (OMA.S_oeis_a374242.toep σ).det.natAbs = 1
```

**Python** (standard library only):

```sh
cd scripts
python3 verify_family.py 11 3   # exact determinants for odd m <= 11, k <= 3 (all -1)
python3 check_lemmas.py 11 3    # every intermediate identity of PROOF.md, and the 4x4 core
python3 search_n18.py 3         # the negative search at n = 18 (stride 3; stride 5 takes longer)
```

## Repository layout

| Path | Contents |
|---|---|
| `PROOF.md` | the proof, with a map from each lemma to its Lean name |
| `lean/A374242Unit.lean` | standalone Lean 4 proof (imports only Mathlib) |
| `lean/Verify.lean` | prints the main statements and their axioms |
| `lefttosolve/oeis-a374242.R1.H2.R2.lean` | the same proof, packaged as the lefttosolve reduction |
| `scripts/` | construction, exact determinants, lemma checks, the n = 18 search |

## What remains open

- **n = 2^a + 2** (6, 10, 18, 34, 66, …): the construction needs an odd m ≥ 3 dividing (n−2)/4.
  OEIS gives a(6) = a(10) = 9, so these dimensions may be genuinely exceptional. a(18) is unknown.
  No residue-fold permutation with stride 3 or 5 gives |det| = 1 at n = 18.
- **Odd n**: not addressed here.

## Credits

- The problem: OEIS A374242 (Stefano Spezia). The Lean statement is from lefttosolve.com
  (`statements/oeis-a374242.lean`).
- The merged lefttosolve reduction `oeis-a374242.R1`, whose step R1.H2 this work reduces. Its
  "kernel modulo every prime" argument is reused here.
- The m = 3 case (n = 12t + 14) was found first by sunidhiashtekar on lefttosolve (pull request
  #226071).
- This work: ztw139, developed with Claude Code (Claude Opus 5.5).

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
