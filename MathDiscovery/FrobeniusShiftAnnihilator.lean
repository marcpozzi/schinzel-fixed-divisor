import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

namespace MathDiscovery.FrobeniusShiftAnnihilator

open scoped BigOperators
open Finset

/-!
# Frobenius–Lucas Shift-Annihilators, Frobenius–Simplex Zero-Sum Theorem,
# Polarized Multilinear Subfield Rigidity, and `ZMod (p^2)` Kummer–Fermat-Quotient Dichotomy

Formalizes Campaign 7 Flagship 2 (`DISC-0029` / `CAND-0228` & `CAND-0229`), using entirely
elementary algebraic and number-theoretic machinery (bivariate `MvPolynomial` equivalence,
`AGL_1` affine invariance, Brown completeness induction, Lucas and Kummer congruences, a
multilinear polarized evaluation identity, Euler–Lagrange divided differences, and dual
Euler/Fermat-quotient congruences modulo `p ^ 2` — no scheme or abstract tensor-product
infrastructure is assumed or claimed):

1. **Core Framework:** `IsShiftAnnihilator`, bivariate `MvPolynomial (Fin 2) R` equivalence
   (`isShiftAnnihilator_iff_mvPolynomial`), ring-homomorphism functoriality, and full
   `AGL_1` affine invariance.
2. **Part 1 — Frobenius–Simplex Zero-Sum Theorem & Complete `𝔽_{p^r}` Dichotomy:**
   - `frobenius_simplex_zeroSum_tfae`: exact 3-way TFAE linking proper zero-sum sub-vectors
     mod `b ^ r - 1`, exact Frobenius index `1` attainment `rotatedWeight b e k = b ^ r - 1`
     for some rotation `k` and proper sub-vector `e ≤ c`, and `∀ k, b ^ r ≤ rotatedWeight b c k`.
   - `card_valid_strideVectors_two` (`= b ^ 3`, including `(0, 0)` for `d = 0`) and
     `card_valid_strideVectors_two_nonzero` (`= b ^ 3 - 1`, excluding `(0, 0)`).
   - `exists_shiftAnnihilator_finiteField_iff`: complete existence dichotomy over every finite
     field `𝔽_{p^r}` (for all `d : ℕ`, with `1 ≤ r` derived automatically).
3. **Part 2 — Polarized Multilinear Lower Bound & Rigid Affine-Subfield Classification:**
   - `polarized_shiftAnnihilator_identity`: multilinear evaluation identity over ANY field `K`
     of prime characteristic `p` (finite, infinite, or imperfect).
   - `digitSum_add_one_le_card_of_isShiftAnnihilator`: universal lower bound
     `digitSum p d + 1 ≤ A.card`.
   - `minimal_shiftAnnihilator_affine_subfield`: rigid affine-subfield classification (exposing
     an anchor shift `τ ∈ A`) for all `d` with `2 ≤ (digitPositions p d).card`.
   - `exists_minimal_shiftAnnihilator_iff_exists_finset` and `exists_minimal_shiftAnnihilator_iff`:
     exact sharp-minimum dichotomy `t_min(d; K) = s_p(d) + 1`.
4. **Part 3 — Exact Non-Subgroup Collapse at `d = 13` in Characteristic `3`:**
   - `not_exists_shiftAnnihilator_d13_card_le_four` (universal over any char-3 field `K`),
     `exists_shiftAnnihilator_d13_card_five` (explicit 5-point witness),
     `exists_shiftAnnihilator_d13_F27` (`t_min(13; 𝔽_27) = 5`), and
     `exists_shiftAnnihilator_d13_algClosed` (`t_min(13; 𝔽̄_3) = 5` over any algebraically
     closed field of characteristic `3` via `IsAlgClosed.exists_root`).
5. **Part 4 — Total Destruction over `ZMod (p ^ m)` (`m ≥ 2`) & Exact 3-Tier `ZMod (p ^ 2)`
   Kummer–Fermat-Quotient Dichotomy:**
   Letting `H(d) := digitSum p d - d % p = digitSum p (d / p)` (the sum of base-`p` digits
   of `⌊d / p⌋`, proved equal in `digitSum_sub_mod_eq_digitSum_div`):
   - `exists_monic_shiftAnnihilator_zmod_pow_iff`: for every prime `p`, `m ≥ 2`, and `d : ℕ`,
     a monic (`γ = 1`) shift-annihilator exists over `ZMod (p ^ m)` iff `d < p`.
   - `shiftAnnihilator_zmod_sq_boundary`: explicit `2p`-point boundary identity mod `p ^ 2`
     whenever `digitSum p d = p` and `d % p ≠ 0`.
   - `zmod_sq_shiftAnnihilator_trichotomy` and its sharp equivalence companion
     `zmod_sq_shiftAnnihilator_trichotomy_iff`: exact 3-tier partition of all `d : ℕ` over
     `ZMod (p ^ 2)` into Tier 0 (`d < p`, unit targets), Tier 1 (`p ≤ d ∧ s_p(d) ≤ p ∧ H(d) ≤ p - 1`,
     non-unit targets with exact `γ = (p : ZMod (p ^ 2))` achievable), and Tier 2
     (`p + 1 ≤ s_p(d) ∨ p ≤ H(d)`, forcing `γ = 0`).

## Scope Relative to Donahue's Open Problem `O3`

In the passive 2-register catalytic powering framework of Donahue (2026), Open Problem `O3` asks
for a general closed-form combinatorial characterization of `RP_{𝔽_{p^e}}^{pass}(2, t)` over
non-prime finite extension fields (`e ≥ 2`). This module resolves **two exact halves** of `O3`
for monomials `x ^ d`:
- the **monomial computability / existence half** (`t_min(d; 𝔽_{p^r}) < ∞`, Part 1), and
- the **sharp-minimum half** (`t_min(d; K) = s_p(d) + 1`, Part 2, valid over arbitrary char-`p` fields).

Determining general intermediate minimal shift counts `t_min(d; 𝔽_{p^r}) ∈ (s_p(d) + 1, ∞)`
(beyond concrete cases such as `t_min(13; 𝔽_27) = 5`) and characterizing multi-monomial
polynomials in `RP_{𝔽_{p^r}}^{pass}(2, t)` remain open.

## Prior Art & Literature Attribution

- **Alexander S. Donahue (2026)**, *Prime-Field Digit-Sum Dichotomy and Improved Three-Register
  Powering Exponents in Passive Catalytic Register Programs*, `catalytic-register-frontiers`
  (`thm:T1` / `t1_digit_sum_dichotomy`, `T1e` / `t1e_extension_field_separation`, Open Problem `O3`),
  Zenodo DOI `10.5281/zenodo.24517198`.
- **Antoine Vinciguerra (2026)**, *An Operator Approach to Register Programs for Catalytic
  Computing*, `arXiv:2609.18692`.
- **Heng Li & Xizhi Liu (2026)**, *Sharp bounds for minimal dependencies of linear-form powers*,
  `arXiv:2606.24349` (related minimal-dependency bounds for linear-form powers, context for Part 2a).
- **Lewen Wang, Huawei Wu & Sihuang Hu (2026)**, *3-Designs from `GL_2(𝔽_q)`-Invariant Subspaces
  of `𝔽_q[X, Y]_k`*, `arXiv:2604.21183` (contrasted with the Part 2b rigid affine-subfield
  classification of minimal shift-annihilators).
- **J. L. Brown, Jr. (1961)**, *Note on Complete Sequences of Integers*, Amer. Math. Monthly
  68(6):557–560 (completeness criterion used as a lemma in Part 1).
- **A. J. Kempner (1921)**, *Polynomials and their residue systems*, Trans. Amer. Math. Soc. 22,
  and **L. Carlitz (1964)**, *Functions and polynomials (mod `p^n`)*, Acta Arith. 9 (classical
  polynomial-function background over `ZMod (p ^ m)`, contrasted with Part 4 formal-polynomial
  shift-annihilation over `ZMod (p ^ m)`).

## Calibrated Novelty (`MASTERPLAN.md §12`)

- **Overall:** `N2–N3` (containing two genuine `N3` core theorems: Part 2b & Part 4).
- **Part 1a/b** (`frobenius_simplex_zeroSum_tfae`, `exists_shiftAnnihilator_finiteField_iff`): `N2+` (borderline `N3`).
- **Part 1c** (`card_valid_strideVectors_two`, `card_valid_strideVectors_two_nonzero`): `N1` / `N2-low`.
- **Part 2a** (`digitSum_add_one_le_card_of_isShiftAnnihilator`): `N2`.
- **Part 2b** (`minimal_shiftAnnihilator_affine_subfield`, `exists_minimal_shiftAnnihilator_iff`): `N3`.
- **Part 3** (`d = 13` exact 5-point collapse over `𝔽_27` and algebraically closed char-3 fields): `N2`.
- **Part 4** (`exists_monic_shiftAnnihilator_zmod_pow_iff`, `shiftAnnihilator_zmod_sq_boundary`,
  `zmod_sq_shiftAnnihilator_trichotomy`, `zmod_sq_shiftAnnihilator_trichotomy_iff`): `N3`.
-/

/-! ## Section 0: Core Definitions, `MvPolynomial` Characterization, and `AGL_1` Invariance -/

/-- A shift-annihilator of degree `d` and target `γ` over a commutative ring `R`
is a finite set of shifts `A : Finset R` and weights `c : R → R` such that
`(d.choose k) * ∑ a ∈ A, c a * a ^ k = 0` for all `k < d` and `∑ a ∈ A, c a * a ^ d = γ`. -/
def IsShiftAnnihilator {R : Type*} [CommRing R] (d : ℕ) (γ : R)
    (A : Finset R) (c : R → R) : Prop :=
  (∀ k < d, (d.choose k : R) * ∑ a ∈ A, c a * a ^ k = 0) ∧
  ∑ a ∈ A, c a * a ^ d = γ

/-- Monomial exponent `u^(d-k) x^k` in `Fin 2 →₀ ℕ`. -/
private noncomputable def biMonom (d k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d - k) + Finsupp.single 1 k

private lemma biMonom_apply_zero (d k : ℕ) : biMonom d k 0 = d - k := by
  simp [biMonom]

private lemma biMonom_apply_one (d k : ℕ) : biMonom d k 1 = k := by
  simp [biMonom]

private lemma coeff_X0_add_C_mul_X1_pow {R : Type*} [CommRing R] (a : R) (d : ℕ)
    (m : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d).coeff m =
      if m 0 + m 1 = d then (d.choose (m 1) : R) * a ^ (m 1) else 0 := by
  have h1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X (1 : Fin 2)) ^ d =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.C ((d.choose k : R) * a ^ k) *
          MvPolynomial.monomial (biMonom d k) (1 : R) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (d - k) =
        MvPolynomial.monomial (Finsupp.single 0 (d - k)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ k =
        MvPolynomial.monomial (Finsupp.single 1 k) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hmon : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d - k)) (1 : R) *
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) k) (1 : R) =
        MvPolynomial.monomial (biMonom d k) (1 : R) := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one, biMonom]
    rw [mul_pow, ← map_pow, hX0, hX1]
    calc MvPolynomial.C (a ^ k) * MvPolynomial.monomial (Finsupp.single 1 k) 1 *
          MvPolynomial.monomial (Finsupp.single 0 (d - k)) 1 * (d.choose k : MvPolynomial (Fin 2) R)
        = (MvPolynomial.C (a ^ k) * (d.choose k : MvPolynomial (Fin 2) R)) *
          (MvPolynomial.monomial (Finsupp.single 0 (d - k)) 1 *
            MvPolynomial.monomial (Finsupp.single 1 k) 1) := by ring
      _ = MvPolynomial.C ((d.choose k : R) * a ^ k) * MvPolynomial.monomial (biMonom d k) 1 := by
          rw [hmon, MvPolynomial.C_mul, MvPolynomial.C_eq_natCast]; ring
  rw [h1, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · have hm1 : m 1 ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (m 1)]
    · have hmeq : biMonom d (m 1) = m := by
        ext i
        fin_cases i
        · simp [biMonom]; omega
        · simp [biMonom]
      simp [hmeq]
    · intro k _ hkne
      have hne : biMonom d k ≠ m := by
        intro heq
        apply hkne
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simpa [biMonom] using this
      simp [hne]
    · intro hnot; exact absurd hm1 hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hne : biMonom d k ≠ m := by
      intro heq
      apply hm
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [biMonom] at h0 h1
      omega
    simp [hne]

/-- Bivariate `MvPolynomial (Fin 2) R` characterization of `IsShiftAnnihilator`. -/
theorem isShiftAnnihilator_iff_mvPolynomial {R : Type*} [CommRing R]
    (d : ℕ) (γ : R) (A : Finset R) (c : R → R) :
    IsShiftAnnihilator d γ A c ↔
      ∑ a ∈ A, MvPolynomial.C (c a) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d =
        MvPolynomial.C γ * MvPolynomial.X (1 : Fin 2) ^ d := by
  constructor
  · rintro ⟨h_low, h_top⟩
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, coeff_X0_add_C_mul_X1_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hm1 : m 0 + m 1 = d
    · simp only [hm1, ↓reduceIte]
      by_cases hm2 : Finsupp.single (1 : Fin 2) d = m
      · simp only [hm2, ↓reduceIte, mul_one]
        have hm1d : m 1 = d := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hm2
          simpa using this.symm
        simpa [hm1d] using h_top
      · simp only [hm2, ↓reduceIte, mul_zero]
        have hlt : m 1 < d := by
          by_contra hge
          push Not at hge
          have hm1d : m 1 = d := by omega
          have hm0 : m 0 = 0 := by omega
          apply hm2
          ext i; fin_cases i <;> simp [hm0, hm1d]
        calc ∑ a ∈ A, c a * ((d.choose (m 1) : R) * a ^ m 1)
            = (d.choose (m 1) : R) * ∑ a ∈ A, c a * a ^ m 1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := h_low (m 1) hlt
    · simp only [hm1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      have hm2 : Finsupp.single (1 : Fin 2) d ≠ m := by
        intro heq
        apply hm1
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h0 h1
        omega
      simp [hm2]
  · intro hpoly
    constructor
    · intro k hk
      have hc := congr_arg (fun p : MvPolynomial (Fin 2) R => p.coeff (biMonom d k)) hpoly
      rw [MvPolynomial.coeff_sum] at hc
      simp only [MvPolynomial.coeff_C_mul, coeff_X0_add_C_mul_X1_pow,
        biMonom_apply_zero, biMonom_apply_one,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
      have hsum : d - k + k = d := Nat.sub_add_cancel hk.le
      have hne : Finsupp.single (1 : Fin 2) d ≠ biMonom d k := by
        intro heq
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [biMonom] at this
        omega
      simp only [hsum, ↓reduceIte, hne, mul_zero] at hc
      calc (d.choose k : R) * ∑ a ∈ A, c a * a ^ k
          = ∑ a ∈ A, c a * ((d.choose k : R) * a ^ k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := hc
    · have hc := congr_arg (fun p : MvPolynomial (Fin 2) R => p.coeff (Finsupp.single (1 : Fin 2) d)) hpoly
      rw [MvPolynomial.coeff_sum] at hc
      simp only [MvPolynomial.coeff_C_mul, coeff_X0_add_C_mul_X1_pow,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
      simpa using hc

/-- Functorial pushforward of a shift-annihilator along any ring homomorphism `f : R →+* S`. -/
theorem IsShiftAnnihilator.map {R S : Type*} [CommRing R] [CommRing S] [DecidableEq S]
    {d : ℕ} {γ : R} {A : Finset R} {c : R → R} (h : IsShiftAnnihilator d γ A c) (f : R →+* S) :
    IsShiftAnnihilator d (f γ) (A.image f)
      (fun b => ∑ a ∈ A.filter (fun a => f a = b), f (c a)) := by
  have hsum : ∀ k : ℕ,
      ∑ b ∈ A.image f, (∑ a ∈ A.filter (fun a => f a = b), f (c a)) * b ^ k =
        f (∑ a ∈ A, c a * a ^ k) := by
    intro k
    rw [map_sum]
    have h1 : ∀ b ∈ A.image f,
        (∑ a ∈ A.filter (fun a => f a = b), f (c a)) * b ^ k =
          ∑ a ∈ A.filter (fun a => f a = b), f (c a * a ^ k) := by
      intro b _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_filter] at ha
      rw [map_mul, map_pow, ha.2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha) _
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum k]
    have := congr_arg f (h.1 k hk)
    simpa [map_mul, map_natCast] using this
  · rw [hsum d, h.2]

/-- Scaling the weights of a shift-annihilator by `μ : R`. -/
theorem IsShiftAnnihilator.scale_weights {R : Type*} [CommRing R]
    {d : ℕ} {γ : R} {A : Finset R} {c : R → R}
    (h : IsShiftAnnihilator d γ A c) (μ : R) :
    IsShiftAnnihilator d (μ * γ) A (fun a => μ * c a) := by
  have hsum : ∀ k : ℕ, ∑ a ∈ A, (μ * c a) * a ^ k = μ * ∑ a ∈ A, c a * a ^ k := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum k, mul_left_comm, h.1 k hk, mul_zero]
  · rw [hsum d, h.2]

/-- Translation invariance of `IsShiftAnnihilator` over any commutative ring `R`. -/
theorem IsShiftAnnihilator.translate {R : Type*} [CommRing R] [DecidableEq R]
    {d : ℕ} {γ : R} {A : Finset R} {c : R → R}
    (h : IsShiftAnnihilator d γ A c) (τ : R) :
    IsShiftAnnihilator d γ (A.image (· + τ)) (fun b => c (b - τ)) := by
  rw [isShiftAnnihilator_iff_mvPolynomial] at h ⊢
  let φ : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if i = 0 then MvPolynomial.X 0 + MvPolynomial.C τ * MvPolynomial.X 1
                else MvPolynomial.X 1)
  have hφ := congr_arg φ h
  rw [map_sum, map_mul, map_pow] at hφ
  have hφC : ∀ r : R, φ (MvPolynomial.C r) = MvPolynomial.C r := fun r =>
    MvPolynomial.eval₂Hom_C _ _ r
  have hφX0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C τ * MvPolynomial.X 1 := by
    simp [φ]
  have hφX1 : φ (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    simp [φ]
  rw [hφC, hφX1] at hφ
  rw [Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)]
  rw [← hφ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [add_sub_cancel_right, map_mul, map_pow, map_add, hφC, hφX0, hφX1]
  ring

/-- Unit scaling invariance of `IsShiftAnnihilator` over any commutative ring `R`. -/
theorem IsShiftAnnihilator.scale_units {R : Type*} [CommRing R] [DecidableEq R]
    {d : ℕ} {γ : R} {A : Finset R} {c : R → R}
    (h : IsShiftAnnihilator d γ A c) (u : Rˣ) :
    IsShiftAnnihilator d (γ * (u : R) ^ d) (A.image (fun a => (u : R) * a))
      (fun b => c (((u⁻¹ : Rˣ) : R) * b)) := by
  have hinj : Function.Injective (fun a : R => (u : R) * a) := fun x y hxy => by
    have := congr_arg (fun z : R => ((u⁻¹ : Rˣ) : R) * z) hxy
    simpa [← mul_assoc] using this
  have hsum : ∀ k : ℕ,
      ∑ b ∈ A.image (fun a => (u : R) * a), c (((u⁻¹ : Rˣ) : R) * b) * b ^ k =
        (u : R) ^ k * ∑ a ∈ A, c a * a ^ k := by
    intro k
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinv : ((u⁻¹ : Rˣ) : R) * ((u : R) * a) = a := by
      rw [← mul_assoc]; simp
    rw [hinv, mul_pow]
    ring
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum k, mul_left_comm, h.1 k hk, mul_zero]
  · rw [hsum d, h.2, mul_comm]

/-- Full `AGL_1(K)` affine invariance of `IsShiftAnnihilator` over a field `K` (preserving `γ`). -/
theorem IsShiftAnnihilator.affine_field {K : Type*} [Field K] [DecidableEq K]
    {d : ℕ} {γ : K} {A : Finset K} {c : K → K}
    (h : IsShiftAnnihilator d γ A c) (τ : K) {lam : K} (hlam : lam ≠ 0) :
    IsShiftAnnihilator d γ (A.image (fun a => (a - τ) / lam))
      (fun b => lam ^ d * c (lam * b + τ)) := by
  let u : Kˣ := Units.mk0 lam⁻¹ (inv_ne_zero hlam)
  have htr := h.translate (-τ)
  have hsc := htr.scale_units u
  have hwt := hsc.scale_weights (lam ^ d)
  have hγ : lam ^ d * (γ * (u : K) ^ d) = γ := by
    change lam ^ d * (γ * (lam⁻¹) ^ d) = γ
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hlam, one_pow, mul_one]
  have hA : (A.image (· + -τ)).image (fun a => (u : K) * a) =
      A.image (fun a => (a - τ) / lam) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    change lam⁻¹ * (a + -τ) = (a - τ) / lam
    rw [sub_eq_add_neg, div_eq_inv_mul]
  have hc : (fun b : K => lam ^ d * c (((u⁻¹ : Kˣ) : K) * b - -τ)) =
      (fun b : K => lam ^ d * c (lam * b + τ)) := by
    ext b
    change lam ^ d * c ((lam⁻¹)⁻¹ * b - -τ) = lam ^ d * c (lam * b + τ)
    rw [inv_inv, sub_neg_eq_add]
  rw [hγ, hA, hc] at hwt
  exact hwt

/-! ## Section 1: Base-`p` Digits, Lucas's Theorem, and Combinatorial Digit Helpers -/

/-- Sum of base-`p` digits of `d`. -/
def digitSum (p d : ℕ) : ℕ := (Nat.digits p d).sum

/-- The finset of base-`p` digit positions of `d` where the digit is nonzero. -/
def digitPositions (p d : ℕ) : Finset ℕ :=
  (Finset.range (Nat.digits p d).length).filter (fun i => (Nat.digits p d).getD i 0 ≠ 0)

/-- The gcd of all differences `j - i` between nonzero base-`p` digit positions of `d`. -/
def digitSpacingGCD (p d : ℕ) : ℕ :=
  (digitPositions p d ×ˢ digitPositions p d).gcd (fun ij => ij.2 - ij.1)

/-- Sum of base-`p` digits of `d` grouped by residue class modulo `r`. -/
def stridedDigitSum (p r d : ℕ) : Fin r → ℕ :=
  fun j =>
    ∑ m ∈ Finset.range (Nat.digits p d).length,
      if m % r = j.1 then (Nat.digits p d).getD m 0 else 0

lemma digits_getD_eq_div_mod {b : ℕ} (hb : 2 ≤ b) (n m : ℕ) :
    (Nat.digits b n).getD m 0 = n / b ^ m % b := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by omega) hn]
      cases m with
      | zero => simp
      | succ m =>
        simp only [List.getD_cons_succ]
        rw [ih (n / b) (Nat.div_lt_self hn (by omega)) m, pow_succ', Nat.div_div_eq_div_mul]

lemma digits_getD_lt_base {b : ℕ} (hb : 2 ≤ b) (n m : ℕ) :
    (Nat.digits b n).getD m 0 < b := by
  rw [digits_getD_eq_div_mod hb]
  exact Nat.mod_lt _ (by omega)

lemma div_pow_eq_zero_of_digits_length_le {b : ℕ} (hb : 2 ≤ b) (n m : ℕ)
    (hm : (Nat.digits b n).length ≤ m) : n / b ^ m = 0 := by
  apply Nat.div_eq_of_lt
  have hlt : n < b ^ (Nat.digits b n).length := Nat.lt_base_pow_length_digits (by omega)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hm)

lemma eq_sum_digits_pow {b : ℕ} (n : ℕ) :
    n = ∑ m ∈ Finset.range (Nat.digits b n).length, ((Nat.digits b n).getD m 0) * b ^ m := by
  have h : ∀ L : List ℕ, Nat.ofDigits b L = ∑ m ∈ Finset.range L.length, L.getD m 0 * b ^ m := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
        List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
  rw [← h (Nat.digits b n), Nat.ofDigits_digits]

lemma digitSum_eq_sum_range (b n : ℕ) :
    digitSum b n = ∑ m ∈ Finset.range (Nat.digits b n).length, (Nat.digits b n).getD m 0 := by
  unfold digitSum
  have h : ∀ L : List ℕ, L.sum = ∑ m ∈ Finset.range L.length, L.getD m 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ, ih]
      omega
  exact h (Nat.digits b n)

/-- For any base `b ≥ 2` and `d : ℕ`, the high-digit sum `H_b(d) := digitSum b d - d % b`
equals `digitSum b (d / b)` (i.e., `s_b(⌊d / b⌋)`). -/
lemma digitSum_sub_mod_eq_digitSum_div {b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    digitSum b d - d % b = digitSum b (d / b) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_def' (by omega) hd, List.sum_cons]
    omega

lemma sum_digits_div_pow_mod {b : ℕ} (hb : 2 ≤ b) {L : ℕ} (f : ℕ → ℕ)
    (hf : ∀ m < L, f m < b) (k : ℕ) :
    (∑ m ∈ Finset.range L, f m * b ^ m) / b ^ k % b = if k < L then f k else 0 := by
  induction L generalizing f k with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ x ∈ Finset.range L, f (x + 1) * b ^ (x + 1) =
        b * ∑ x ∈ Finset.range L, f (x + 1) * b ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
    rw [hmul, pow_zero, mul_one]
    have hf0 : f 0 < b := hf 0 (Nat.zero_lt_succ L)
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hf0]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hf0, add_zero]
      have := ih (fun x => f (x + 1)) (fun x hx => hf (x + 1) (Nat.succ_lt_succ hx)) k
      simpa using this

lemma modEq_digitSum {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    n ≡ digitSum b n [MOD (b - 1)] := by
  have hb1 : b ≡ 1 [MOD (b - 1)] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).2 dvd_rfl).symm
  have hgen : ∀ (L : ℕ) (f : ℕ → ℕ),
      (∑ m ∈ Finset.range L, f m * b ^ m) ≡ (∑ m ∈ Finset.range L, f m) [MOD (b - 1)] := by
    intro L f
    induction L with
    | zero => simp [Nat.ModEq.refl]
    | succ L ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ih.add ?_
      have hp := hb1.pow L
      rw [one_pow] at hp
      simpa using Nat.ModEq.mul_left (f L) hp
  calc n = ∑ m ∈ Finset.range (Nat.digits b n).length, ((Nat.digits b n).getD m 0) * b ^ m :=
        eq_sum_digits_pow (b := b) n
    _ ≡ ∑ m ∈ Finset.range (Nat.digits b n).length, (Nat.digits b n).getD m 0 [MOD (b - 1)] :=
        hgen _ _
    _ = digitSum b n := (digitSum_eq_sum_range b n).symm

lemma prime_dvd_prod_range_iff {p : ℕ} (hp : p.Prime) (L : ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ m ∈ Finset.range L, f m ↔ ∃ m < L, p ∣ f m := by
  induction L with
  | zero => simp [hp.not_dvd_one]
  | succ L ih =>
    rw [Finset.prod_range_succ, hp.dvd_mul, ih]
    constructor
    · rintro (⟨m, hm, hd⟩ | hd)
      · exact ⟨m, Nat.lt_succ_of_lt hm, hd⟩
      · exact ⟨L, Nat.lt_succ_self L, hd⟩
    · rintro ⟨m, hm, hd⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
      · exact Or.inl ⟨m, hlt, hd⟩
      · exact Or.inr hd

lemma not_dvd_choose_iff_digits_le {p : ℕ} [hp : Fact p.Prime] (d k : ℕ) :
    ¬ p ∣ d.choose k ↔ ∀ m : ℕ, k / p ^ m % p ≤ d / p ^ m % p := by
  have hp_pos : 0 < p := hp.out.pos
  have hL : ∃ L : ℕ, d < p ^ L ∧ k < p ^ L := by
    refine ⟨max d k + 1, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left d k) (Nat.lt_pow_self hp.out.one_lt) |> fun h =>
        lt_of_lt_of_le h (Nat.pow_le_pow_right hp_pos (Nat.le_succ _))
    · exact lt_of_le_of_lt (le_max_right d k) (Nat.lt_pow_self hp.out.one_lt) |> fun h =>
        lt_of_lt_of_le h (Nat.pow_le_pow_right hp_pos (Nat.le_succ _))
  obtain ⟨L, hdL, hkL⟩ := hL
  have hluc : d.choose k ≡ ∏ m ∈ Finset.range L, (d / p ^ m % p).choose (k / p ^ m % p) [MOD p] :=
    Choose.lucas_theorem_nat hdL hkL
  have hdvd_iff : p ∣ d.choose k ↔ p ∣ ∏ m ∈ Finset.range L, (d / p ^ m % p).choose (k / p ^ m % p) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hluc]
  rw [hdvd_iff, prime_dvd_prod_range_iff hp.out]
  push Not
  constructor
  · intro h m
    by_cases hm : m < L
    · have hnd := h m hm
      by_contra hgt
      push Not at hgt
      rw [Nat.choose_eq_zero_of_lt hgt] at hnd
      exact hnd (dvd_zero p)
    · push Not at hm
      have hk0 : k / p ^ m = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hkL (Nat.pow_le_pow_right hp_pos hm))
      simp [hk0]
  · intro h m _
    have hle : k / p ^ m % p ≤ d / p ^ m % p := h m
    have hlt : d / p ^ m % p < p := Nat.mod_lt _ hp_pos
    intro hdvd
    have h1 : p ∣ (d / p ^ m % p).factorial := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hle
      have : p ∣ (d / p ^ m % p).choose (k / p ^ m % p) * (k / p ^ m % p).factorial *
          (d / p ^ m % p - k / p ^ m % p).factorial :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      rwa [hfac] at this
    have hnot_fac : ∀ n < p, ¬ p ∣ n.factorial := by
      intro n hn
      induction n with
      | zero => exact hp.out.not_dvd_one
      | succ n ih =>
        rw [Nat.factorial_succ, hp.out.dvd_mul]
        push Not
        exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn, ih (Nat.lt_of_succ_lt hn)⟩
    exact hnot_fac _ hlt h1

lemma exists_sub_le_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (e : ℕ)
    (he : e ≤ ∑ m ∈ S, f m) :
    ∃ g : ι → ℕ, (∀ m ∈ S, g m ≤ f m) ∧ ∑ m ∈ S, g m = e := by
  induction S using Finset.induction_on generalizing e with
  | empty =>
    simp at he
    exact ⟨fun _ => 0, by simp, by simp [he]⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha] at he
    let ea := min e (f a)
    have hea_le_e : ea ≤ e := min_le_left _ _
    have hea_le_fa : ea ≤ f a := min_le_right _ _
    have hrem : e - ea ≤ ∑ m ∈ S, f m := by omega
    obtain ⟨g, hg_le, hg_sum⟩ := ih (e - ea) hrem
    refine ⟨fun m => if m = a then ea else g m, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_insert.1 hm with rfl | hmS
      · simpa using hea_le_fa
      · have hne : m ≠ a := fun h => ha (h ▸ hmS)
        simpa [hne] using hg_le m hmS
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsumS : ∑ m ∈ S, (if m = a then ea else g m) = ∑ m ∈ S, g m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hne : m ≠ a := fun h => ha (h ▸ hm)
        simp [hne]
      rw [hsumS, hg_sum]
      omega

/-! ## Section 2: Part 1 — Frobenius–Simplex Zero-Sum Theorem & Complete `𝔽_{p^r}` Dichotomy -/

/-- The `k`-th cyclically rotated base-`b` weight of a stride vector `c : Fin r → ℕ`. -/
def rotatedWeight (b : ℕ) {r : ℕ} (c : Fin r → ℕ) (k : Fin r) : ℕ :=
  ∑ i : Fin r, c ⟨(k.1 + i.1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ * b ^ i.1

/-- Partial sum of the first `m` terms of `rotatedWeight b c k`. -/
private def partialRotatedWeight (b : ℕ) {r : ℕ} (hr : 1 ≤ r) (c : Fin r → ℕ)
    (k : Fin r) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, c ⟨(k.1 + i) % r, Nat.mod_lt _ hr⟩ * b ^ i

private lemma rotatedWeight_eq_partial {b r : ℕ} (hr : 1 ≤ r) (c : Fin r → ℕ) (k : Fin r) :
    rotatedWeight b c k = partialRotatedWeight b hr c k r := by
  unfold rotatedWeight partialRotatedWeight
  rw [Fin.sum_univ_eq_sum_range (fun i => c ⟨(k.1 + i) % r, Nat.mod_lt _ hr⟩ * b ^ i)]

/-- Exact rotation identity linking `rotatedWeight b c (k + m mod r)`, `rotatedWeight b c k`,
and the partial sum `partialRotatedWeight b hr c k m`. -/
private lemma mul_rotatedWeight_shift_eq {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (c : Fin r → ℕ) (k : Fin r) {m : ℕ} (hm : m ≤ r) :
    b ^ m * rotatedWeight b c ⟨(k.1 + m) % r, Nat.mod_lt _ hr⟩ =
      rotatedWeight b c k + (b ^ r - 1) * partialRotatedWeight b hr c k m := by
  have hbr : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
  let A := partialRotatedWeight b hr c k m
  let B := ∑ j ∈ Finset.range (r - m), c ⟨(k.1 + m + j) % r, Nat.mod_lt _ hr⟩ * b ^ j
  have hWk : rotatedWeight b c k = A + b ^ m * B := by
    rw [rotatedWeight_eq_partial hr, partialRotatedWeight]
    have hrange : Finset.range r = Finset.range (m + (r - m)) := by congr 1; omega
    rw [hrange, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    have hidx : (k.1 + (m + j)) % r = (k.1 + m + j) % r := by rw [Nat.add_assoc]
    simp only [hidx]
    ring
  have hWkm : rotatedWeight b c ⟨(k.1 + m) % r, Nat.mod_lt _ hr⟩ = B + b ^ (r - m) * A := by
    rw [rotatedWeight_eq_partial hr, partialRotatedWeight]
    have hrange : Finset.range r = Finset.range ((r - m) + m) := by congr 1; omega
    rw [hrange, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : ((k.1 + m) % r + j) % r = (k.1 + m + j) % r := by
        rw [Nat.mod_add_mod]
      simp only [hidx]
    · dsimp only [A, partialRotatedWeight]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
      have hidx : ((k.1 + m) % r + (r - m + i)) % r = (k.1 + i) % r := by
        rw [Nat.mod_add_mod]
        have heq : k.1 + m + (r - m + i) = (k.1 + i) + r := by omega
        rw [heq, Nat.add_mod_right]
      simp only [hidx]
      ring
  rw [hWkm, hWk, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  have hsub : A + (b ^ r - 1) * A = b ^ r * A := by
    have : (1 + (b ^ r - 1)) * A = b ^ r * A := by rw [Nat.add_sub_of_le hbr]
    linarith
  linarith

private lemma rotatedWeight_modEq_zero {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (c : Fin r → ℕ) (k : Fin r) :
    b ^ k.1 * rotatedWeight b c k ≡ rotatedWeight b c ⟨0, hr⟩ [MOD (b ^ r - 1)] := by
  have h := mul_rotatedWeight_shift_eq hb hr c ⟨0, hr⟩ (Nat.le_of_lt k.2)
  have hk_mod : (0 + k.1) % r = k.1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt k.2]
  have hk_fin : (⟨(0 + k.1) % r, Nat.mod_lt _ hr⟩ : Fin r) = k := Fin.ext hk_mod
  rw [hk_fin] at h
  rw [h, Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma rotatedWeight_dvd_iff {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (c : Fin r → ℕ) (k : Fin r) :
    (b ^ r - 1) ∣ rotatedWeight b c ⟨0, hr⟩ ↔ (b ^ r - 1) ∣ rotatedWeight b c k := by
  have hcop : Nat.Coprime (b ^ k.1) (b ^ r - 1) := by
    apply Nat.Coprime.pow_left
    have hbr : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
    have hcop_pow : Nat.Coprime (b ^ r) (b ^ r - 1) := by
      have : b ^ r = (b ^ r - 1) + 1 := (Nat.sub_add_cancel hbr).symm
      rw [this]
      exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
    have hr_pos : 0 < r := hr
    have hdiv : b ∣ b ^ r := dvd_pow_self b (by omega)
    exact Nat.Coprime.coprime_dvd_left hdiv hcop_pow
  have hmod := rotatedWeight_modEq_zero hb hr c k
  have hiff : (b ^ r - 1) ∣ b ^ k.1 * rotatedWeight b c k ↔ (b ^ r - 1) ∣ rotatedWeight b c ⟨0, hr⟩ := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  rw [← hiff, hcop.symm.dvd_mul_left]

/-- Brown's completeness induction: if partial sums satisfy `b ^ j ≤ S_j + 1` for all `j < n`,
then every `t ≤ S_n` can be represented as `∑ i < n, e i * b ^ i` with `e i ≤ a i`. -/
private lemma brown_completeness {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℕ) :
    ∀ n : ℕ,
      (∀ j < n, b ^ j ≤ (∑ i ∈ Finset.range j, a i * b ^ i) + 1) →
      ∀ t ≤ ∑ i ∈ Finset.range n, a i * b ^ i,
        ∃ e : ℕ → ℕ, (∀ i < n, e i ≤ a i) ∧ ∑ i ∈ Finset.range n, e i * b ^ i = t := by
  intro n
  induction n with
  | zero =>
    intro _ t ht
    simp at ht
    exact ⟨fun _ => 0, by simp, by simp [ht]⟩
  | succ n ih =>
    intro hcomp t ht
    rw [Finset.sum_range_succ] at ht
    let S := ∑ i ∈ Finset.range n, a i * b ^ i
    have hbn : b ^ n ≤ S + 1 := hcomp n (Nat.lt_succ_self n)
    have hbp : 0 < b ^ n := Nat.pow_pos (by omega)
    let q := min (a n) (t / b ^ n)
    have hq_le_a : q ≤ a n := min_le_left _ _
    have hq_mul_le : q * b ^ n ≤ t := by
      have h1 : q ≤ t / b ^ n := min_le_right _ _
      calc q * b ^ n ≤ (t / b ^ n) * b ^ n := Nat.mul_le_mul_right _ h1
        _ ≤ t := Nat.div_mul_le_self t (b ^ n)
    have hrem_le : t - q * b ^ n ≤ S := by
      by_cases hle : a n ≤ t / b ^ n
      · have hqeq : q = a n := min_eq_left hle
        rw [hqeq]; omega
      · push Not at hle
        have hqeq : q = t / b ^ n := min_eq_right (le_of_lt hle)
        rw [hqeq]
        have hdivmod : t / b ^ n * b ^ n + t % b ^ n = t := by
          rw [mul_comm]; exact Nat.div_add_mod t (b ^ n)
        have hmodlt : t % b ^ n < b ^ n := Nat.mod_lt t hbp
        omega
    obtain ⟨e, he_le, he_sum⟩ :=
      ih (fun j hj => hcomp j (Nat.lt_succ_of_lt hj)) (t - q * b ^ n) hrem_le
    refine ⟨fun i => if i = n then q else e i, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · simp [ne_of_lt hlt, he_le i hlt]
      · simpa using hq_le_a
    · rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum : ∑ x ∈ Finset.range n, (if x = n then q else e x) * b ^ x =
          ∑ x ∈ Finset.range n, e x * b ^ x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ n := ne_of_lt (Finset.mem_range.1 hx)
        simp [hne]
      rw [hsum, he_sum]
      exact Nat.sub_add_cancel hq_mul_le

/-- **Part 1 (Main Theorem A) — The Frobenius–Simplex Zero-Sum Theorem**:
For any base `b ≥ 2`, `r ≥ 1`, and stride vector `c : Fin r → ℕ`, the following are equivalent:
1. There is a nonempty proper sub-vector `e ≤ c` (`∃ i, 0 < e i` and `∃ i, e i < c i`)
   whose unrotated base-`b` weight `rotatedWeight b e ⟨0, hr⟩` is divisible by `b ^ r - 1`.
2. There exist a cyclic rotation index `k : Fin r` and a nonempty proper sub-vector `e ≤ c`
   whose `k`-th rotated base-`b` weight hits exact Frobenius index `1`, i.e.,
   `rotatedWeight b e k = b ^ r - 1` (this holds for a proper sub-vector `e ≤ c`, not `c` itself).
3. Every cyclic rotation of `c` satisfies `b ^ r ≤ rotatedWeight b c k`. -/
theorem frobenius_simplex_zeroSum_tfae {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) (c : Fin r → ℕ) :
    List.TFAE [
      ∃ e : Fin r → ℕ, (∀ i, e i ≤ c i) ∧ (∃ i, 0 < e i) ∧ (∃ i, e i < c i) ∧
        (b ^ r - 1) ∣ rotatedWeight b e ⟨0, hr⟩,
      ∃ (k : Fin r) (e : Fin r → ℕ), (∀ i, e i ≤ c i) ∧ (∃ i, 0 < e i) ∧ (∃ i, e i < c i) ∧
        rotatedWeight b e k = b ^ r - 1,
      ∀ k : Fin r, b ^ r ≤ rotatedWeight b c k
    ] := by
  have hbr_ge : 2 ≤ b ^ r := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
  tfae_have 2 → 1 := by
    rintro ⟨k, e, hle, hpos, hlt, heq⟩
    refine ⟨e, hle, hpos, hlt, ?_⟩
    rw [rotatedWeight_dvd_iff hb hr e k, heq]
  tfae_have 1 → 3 := by
    rintro ⟨e, hle, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, hdvd⟩ k
    have hdvd_k : (b ^ r - 1) ∣ rotatedWeight b e k := (rotatedWeight_dvd_iff hb hr e k).1 hdvd
    have hpos_k : 0 < rotatedWeight b e k := by
      let j₀ : Fin r := ⟨(i₀.1 + r - k.1) % r, Nat.mod_lt _ hr⟩
      have hidx : (⟨(k.1 + j₀.1) % r, Nat.mod_lt _ hr⟩ : Fin r) = i₀ := by
        apply Fin.ext
        dsimp [j₀]
        rw [Nat.add_mod_mod]
        have : k.1 + (i₀.1 + r - k.1) = i₀.1 + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
      have hterm : 0 < e ⟨(k.1 + j₀.1) % r, Nat.mod_lt _ hr⟩ * b ^ j₀.1 := by
        rw [hidx]
        exact Nat.mul_pos hi₀ (Nat.pow_pos (by omega))
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun i : Fin r =>
          e ⟨(k.1 + i.1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ * b ^ i.1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
    have hge_sub : b ^ r - 1 ≤ rotatedWeight b e k := Nat.le_of_dvd hpos_k hdvd_k
    have hlt_k : rotatedWeight b e k < rotatedWeight b c k := by
      let j₁ : Fin r := ⟨(i₁.1 + r - k.1) % r, Nat.mod_lt _ hr⟩
      have hidx : (⟨(k.1 + j₁.1) % r, Nat.mod_lt _ hr⟩ : Fin r) = i₁ := by
        apply Fin.ext
        dsimp [j₁]
        rw [Nat.add_mod_mod]
        have : k.1 + (i₁.1 + r - k.1) = i₁.1 + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
      refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_right _ (hle _)) ⟨j₁, Finset.mem_univ _, ?_⟩
      rw [hidx]
      exact Nat.mul_lt_mul_of_pos_right hi₁ (Nat.pow_pos (by omega))
    omega
  tfae_have 3 → 2 := by
    intro hall
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ (rotatedWeight b c) hne
    have hcomp : ∀ m < r,
        b ^ m ≤ (∑ i ∈ Finset.range m, c ⟨(k.1 + i) % r, Nat.mod_lt _ hr⟩ * b ^ i) + 1 := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · have hrot := mul_rotatedWeight_shift_eq hb hr c k (le_of_lt hm)
        have hmin_le : rotatedWeight b c k ≤
            rotatedWeight b c ⟨(k.1 + m) % r, Nat.mod_lt _ hr⟩ :=
          hk_min _ (Finset.mem_univ _)
        have hWk_ge : b ^ r ≤ rotatedWeight b c k := hall k
        have hbm_ge : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
        have hineq : (b ^ m - 1) * b ^ r ≤
            (b ^ r - 1) * partialRotatedWeight b hr c k m := by
          have h1 : b ^ m * rotatedWeight b c k ≤
              b ^ m * rotatedWeight b c ⟨(k.1 + m) % r, Nat.mod_lt _ hr⟩ :=
            Nat.mul_le_mul_left _ hmin_le
          have h2 : b ^ m * rotatedWeight b c k =
              rotatedWeight b c k + (b ^ m - 1) * rotatedWeight b c k := by
            have : (1 + (b ^ m - 1)) * rotatedWeight b c k = b ^ m * rotatedWeight b c k := by
              rw [Nat.add_sub_of_le hbm_ge]
            linarith
          have h3 : (b ^ m - 1) * b ^ r ≤ (b ^ m - 1) * rotatedWeight b c k :=
            Nat.mul_le_mul_left _ hWk_ge
          linarith
        have hS_ge : b ^ m ≤ partialRotatedWeight b hr c k m + 1 := by
          by_contra hlt
          push Not at hlt
          have hS_le : partialRotatedWeight b hr c k m ≤ b ^ m - 2 := by omega
          have hbm2 : 2 ≤ b ^ m := by
            calc 2 ≤ b := hb
              _ = b ^ 1 := (pow_one b).symm
              _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm_pos
          have h1 : (b ^ r - 1) * partialRotatedWeight b hr c k m ≤ (b ^ r - 1) * (b ^ m - 2) :=
            Nat.mul_le_mul_left _ hS_le
          have h2 : (b ^ r - 1) * (b ^ m - 2) < (b ^ m - 1) * b ^ r := by
            have hbr1 : (b ^ r - 1) + 1 = b ^ r := by omega
            have hbm1 : (b ^ m - 1) + 1 = b ^ m := by omega
            have hbm2 : (b ^ m - 2) + 2 = b ^ m := by omega
            nlinarith
          omega
        exact hS_ge
    have htarget : b ^ r - 1 ≤
        ∑ i ∈ Finset.range r, c ⟨(k.1 + i) % r, Nat.mod_lt _ hr⟩ * b ^ i := by
      change b ^ r - 1 ≤ partialRotatedWeight b hr c k r
      rw [← rotatedWeight_eq_partial hr]
      have := hall k
      omega
    obtain ⟨e', he'_le, he'_sum⟩ := brown_completeness hb
      (fun i => c ⟨(k.1 + i) % r, Nat.mod_lt _ hr⟩) r hcomp (b ^ r - 1) htarget
    let e : Fin r → ℕ := fun j => e' ((j.1 + r - k.1) % r)
    have he_rot : ∀ i : Fin r, e ⟨(k.1 + i.1) % r, Nat.mod_lt _ hr⟩ = e' i.1 := by
      intro i
      dsimp [e]
      have hidx : ((k.1 + i.1) % r + r - k.1) % r = i.1 := by
        by_cases hki : k.1 + i.1 < r
        · rw [Nat.mod_eq_of_lt hki]
          have : k.1 + i.1 + r - k.1 = i.1 + r := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hmod : (k.1 + i.1) % r = k.1 + i.1 - r := by
            calc (k.1 + i.1) % r = ((k.1 + i.1 - r) + r) % r := by congr 1; omega
              _ = (k.1 + i.1 - r) % r := Nat.add_mod_right _ _
              _ = k.1 + i.1 - r := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : k.1 + i.1 - r + r - k.1 = i.1 := by omega
          rw [this, Nat.mod_eq_of_lt i.2]
      rw [hidx]
    have he_le : ∀ j : Fin r, e j ≤ c j := by
      intro j
      let i : Fin r := ⟨(j.1 + r - k.1) % r, Nat.mod_lt _ hr⟩
      have hidx : (⟨(k.1 + i.1) % r, Nat.mod_lt _ hr⟩ : Fin r) = j := by
        apply Fin.ext
        dsimp [i]
        rw [Nat.add_mod_mod]
        have : k.1 + (j.1 + r - k.1) = j.1 + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have := he'_le i.1 i.2
      rw [hidx] at this
      exact this
    have he_wt : rotatedWeight b e k = b ^ r - 1 := by
      rw [rotatedWeight_eq_partial hr, partialRotatedWeight]
      rw [← he'_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < r := Finset.mem_range.1 hi
      have := he_rot ⟨i, hi'⟩
      simpa using congr_arg (· * b ^ i) this
    have he_pos : ∃ i, 0 < e i := by
      by_contra hall0
      push Not at hall0
      have hzero : rotatedWeight b e k = 0 := by
        unfold rotatedWeight
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : e ⟨(k.1 + i.1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ = 0 :=
          Nat.le_zero.1 (hall0 _)
        simp [h0]
      omega
    have he_lt : ∃ i, e i < c i := by
      by_contra hge
      push Not at hge
      have heq : e = c := funext fun i => le_antisymm (he_le i) (hge i)
      have hWk := hall k
      rw [heq] at he_wt
      omega
    exact ⟨k, e, he_le, he_pos, he_lt, he_wt⟩
  tfae_finish

/-- **Part 1 (Exact `r = 2` Enumeration)**: For any base `b ≥ 2`, the number of stride vectors
`c : Fin 2 → Fin (b ^ 2)` having at least one rotated weight `≤ b ^ 2 - 1` is exactly `b ^ 3`.
Note that this count includes the zero stride vector `c = (0, 0)` (corresponding to degree `d = 0`);
see `card_valid_strideVectors_two_nonzero` for the count `b ^ 3 - 1` of nonzero valid stride vectors. -/
theorem card_valid_strideVectors_two {b : ℕ} (hb : 2 ≤ b) :
    (Finset.univ.filter fun c : Fin 2 → Fin (b ^ 2) =>
      rotatedWeight b (fun i => (c i).1) 0 ≤ b ^ 2 - 1 ∨
      rotatedWeight b (fun i => (c i).1) 1 ≤ b ^ 2 - 1).card = b ^ 3 := by
  have hb2_pos : 0 < b ^ 2 := by nlinarith
  let eEquiv : (Fin 2 → Fin (b ^ 2)) ≃ Fin (b ^ 2) × Fin (b ^ 2) :=
    { toFun := fun c => (c 0, c 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun c => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨x, y⟩ => rfl }
  let S0 : Finset (Fin (b ^ 2) × Fin (b ^ 2)) :=
    Finset.univ.filter (fun p => p.1.1 + p.2.1 * b ≤ b ^ 2 - 1)
  let S1 : Finset (Fin (b ^ 2) × Fin (b ^ 2)) :=
    Finset.univ.filter (fun p => p.2.1 + p.1.1 * b ≤ b ^ 2 - 1)
  have hW0 : ∀ c : Fin 2 → Fin (b ^ 2),
      rotatedWeight b (fun i => (c i).1) 0 = (c 0).1 + (c 1).1 * b := by
    intro c
    simp [rotatedWeight, Fin.sum_univ_two]
  have hW1 : ∀ c : Fin 2 → Fin (b ^ 2),
      rotatedWeight b (fun i => (c i).1) 1 = (c 1).1 + (c 0).1 * b := by
    intro c
    simp [rotatedWeight, Fin.sum_univ_two]
  have hcard_eq :
      (Finset.univ.filter fun c : Fin 2 → Fin (b ^ 2) =>
        rotatedWeight b (fun i => (c i).1) 0 ≤ b ^ 2 - 1 ∨
        rotatedWeight b (fun i => (c i).1) 1 ≤ b ^ 2 - 1).card = (S0 ∪ S1).card := by
    refine Finset.card_bij (fun c _ => eEquiv c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hW0, hW1] at hc
      simp only [Finset.mem_union, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, eEquiv]
      exact hc
    · intro c₁ _ c₂ _ h; exact eEquiv.injective h
    · intro p hp
      refine ⟨eEquiv.symm p, ?_, eEquiv.apply_symm_apply p⟩
      simp only [Finset.mem_union, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hW0, hW1, eEquiv]
      simpa using hp
  rw [hcard_eq]
  have hS0_eq_S1 : S0.card = S1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hb2_sub : b ^ 2 - 1 + 1 = b ^ 2 := by omega
  have hInter : (S0 ∩ S1).card = b ^ 2 := by
    have hbij : (S0 ∩ S1).card = (Finset.range b ×ˢ Finset.range b).card := by
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_inter, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_range]
        constructor <;> nlinarith
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · intro q hq
        simp only [Finset.mem_product, Finset.mem_range] at hq
        have hq1 : q.1 < b ^ 2 := by nlinarith
        have hq2 : q.2 < b ^ 2 := by nlinarith
        refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ?_, rfl⟩
        simp only [Finset.mem_inter, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> nlinarith
    rw [hbij, Finset.card_product, Finset.card_range, sq]
  have h2S0 : 2 * S0.card = b ^ 3 + b ^ 2 := by
    have hS0_sum : S0.card = ∑ y ∈ Finset.range b, (b ^ 2 - y * b) := by
      have hfib : S0.card = ∑ y ∈ Finset.range b, (S0.filter (fun p => p.2.1 = y)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hp
            have hy : p.2.1 < b := by
              simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              nlinarith
            exact ⟨p.2.1, hy, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hne (hp1.2.symm.trans hp2.2)
      rw [hfib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      have hyb_le : y * b ≤ b ^ 2 := by nlinarith
      have hbij : (S0.filter (fun p => p.2.1 = y)).card = (Finset.range (b ^ 2 - y * b)).card := by
        refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, S0, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_range]
          have hpy : p.2.1 = y := hp.2
          rw [hpy] at hp
          omega
        · intro p₁ hp1 p₂ hp2 h
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext (Fin.ext h) (Fin.ext (hp1.2.trans hp2.2.symm))
        · intro x hx
          rw [Finset.mem_range] at hx
          have hx' : x < b ^ 2 := by omega
          have hy' : y < b ^ 2 := by nlinarith
          refine ⟨(⟨x, hx'⟩, ⟨y, hy'⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, S0, Finset.mem_univ, true_and]
          exact ⟨by omega, trivial⟩
      rw [hbij, Finset.card_range]
    rw [hS0_sum, two_mul]
    have hrev : ∑ y ∈ Finset.range b, (b ^ 2 - y * b) =
        ∑ y ∈ Finset.range b, (b ^ 2 - (b - 1 - y) * b) := by
      rw [← Finset.sum_range_reflect (fun y => b ^ 2 - y * b) b]
    conv_lhs => arg 2; rw [hrev]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ y ∈ Finset.range b,
        (b ^ 2 - y * b) + (b ^ 2 - (b - 1 - y) * b) = b ^ 2 + b := by
      intro y hy
      rw [Finset.mem_range] at hy
      have h1 : y * b ≤ b ^ 2 := by nlinarith
      have h2 : (b - 1 - y) * b ≤ b ^ 2 := by
        have : b - 1 - y ≤ b := by omega
        nlinarith
      have h3 : y * b + (b - 1 - y) * b = (b - 1) * b := by
        rw [← add_mul]; congr 1; omega
      have h4 : (b - 1) * b + b = b ^ 2 := by
        have : (b - 1 + 1) * b = b ^ 2 := by rw [Nat.sub_add_cancel (by omega), sq]
        linarith
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hiu := Finset.card_union_add_card_inter S0 S1
  omega

/-- Corollary (`R2`): excluding the zero stride vector `(0, 0)` (corresponding to degree `d = 0`),
the number of nonzero stride vectors `c : Fin 2 → Fin (b ^ 2)` having at least one rotated weight
`≤ b ^ 2 - 1` is exactly `b ^ 3 - 1`. -/
theorem card_valid_strideVectors_two_nonzero {b : ℕ} (hb : 2 ≤ b) :
    (Finset.univ.filter fun c : Fin 2 → Fin (b ^ 2) =>
      (∃ i : Fin 2, 0 < (c i).1) ∧
      (rotatedWeight b (fun i => (c i).1) 0 ≤ b ^ 2 - 1 ∨
       rotatedWeight b (fun i => (c i).1) 1 ≤ b ^ 2 - 1)).card = b ^ 3 - 1 := by
  have hb2_pos : 0 < b ^ 2 := by nlinarith
  let S := Finset.univ.filter fun c : Fin 2 → Fin (b ^ 2) =>
    rotatedWeight b (fun i => (c i).1) 0 ≤ b ^ 2 - 1 ∨
    rotatedWeight b (fun i => (c i).1) 1 ≤ b ^ 2 - 1
  let c₀ : Fin 2 → Fin (b ^ 2) := fun _ => ⟨0, hb2_pos⟩
  have hc₀_mem : c₀ ∈ S := by
    simp [S, c₀, rotatedWeight, Fin.sum_univ_two]
  have hEq : (Finset.univ.filter fun c : Fin 2 → Fin (b ^ 2) =>
      (∃ i : Fin 2, 0 < (c i).1) ∧
      (rotatedWeight b (fun i => (c i).1) 0 ≤ b ^ 2 - 1 ∨
       rotatedWeight b (fun i => (c i).1) 1 ≤ b ^ 2 - 1)) = S.erase c₀ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
    constructor
    · rintro ⟨⟨i, hi⟩, hW⟩
      refine ⟨?_, hW⟩
      intro hceq
      rw [hceq] at hi
      exact Nat.lt_irrefl 0 hi
    · rintro ⟨hne, hW⟩
      refine ⟨?_, hW⟩
      by_contra hno
      push Not at hno
      apply hne
      ext i
      exact Nat.le_zero.1 (hno i)
  rw [hEq, Finset.card_erase_of_mem hc₀_mem, card_valid_strideVectors_two hb]

/-- Auxiliary: if `Fintype.card K = p ^ r` for a finite field `K`, prime `p`, `r ≥ 1`,
then `CharP K p`. -/
private lemma charP_of_card_eq_prime_pow {K : Type*} [Field K] [Fintype K]
    {p r : ℕ} (hp : p.Prime) (hcard : Fintype.card K = p ^ r) :
    CharP K p := by
  have hp_zero : (p : K) = 0 := by
    have hpow : (p : K) ^ r = 0 := by
      rw [← Nat.cast_pow, ← hcard, ← nsmul_one, card_nsmul_eq_zero]
    exact eq_zero_of_pow_eq_zero hpow
  have hdvd : ringChar K ∣ p := (ringChar.spec K p).1 hp_zero
  rcases hp.eq_one_or_self_of_dvd (ringChar K) hdvd with h1 | hq
  · exfalso
    have h1' : (1 : K) = 0 := by
      have := ringChar.Nat.cast_ringChar (R := K)
      rw [h1, Nat.cast_one] at this
      exact this
    exact one_ne_zero h1'
  · rw [← hq]
    exact ringChar.charP K

private lemma pow_modEq_rotatedWeight_zero {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (L : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Finset.range L, f m * b ^ m) ≡
      rotatedWeight b (fun j : Fin r => ∑ m ∈ Finset.range L, if m % r = j.1 then f m else 0)
        ⟨0, hr⟩ [MOD (b ^ r - 1)] := by
  have hbr1 : b ^ r ≡ 1 [MOD (b ^ r - 1)] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow r b (by omega))).2 dvd_rfl).symm
  have hpow_mod : ∀ m : ℕ, b ^ m ≡ b ^ (m % r) [MOD (b ^ r - 1)] := by
    intro m
    have hm : m = r * (m / r) + m % r := (Nat.div_add_mod m r).symm
    conv_lhs => rw [hm, pow_add, pow_mul]
    have h1 : (b ^ r) ^ (m / r) ≡ 1 ^ (m / r) [MOD (b ^ r - 1)] := hbr1.pow (m / r)
    rw [one_pow] at h1
    simpa using h1.mul_right (b ^ (m % r))
  have hstep1 :
      (∑ m ∈ Finset.range L, f m * b ^ m) ≡
        (∑ m ∈ Finset.range L, f m * b ^ (m % r)) [MOD (b ^ r - 1)] := by
    induction L with
    | zero => simp [Nat.ModEq.refl]
    | succ L ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add ((hpow_mod L).mul_left (f L))
  have hstep2 :
      (∑ m ∈ Finset.range L, f m * b ^ (m % r)) =
        rotatedWeight b (fun j : Fin r => ∑ m ∈ Finset.range L, if m % r = j.1 then f m else 0)
          ⟨0, hr⟩ := by
    unfold rotatedWeight
    have hrhs :
        (∑ i : Fin r, (∑ m ∈ Finset.range L, if m % r = ((0 + i.1) % r) then f m else 0) * b ^ i.1) =
          ∑ i : Fin r, ∑ m ∈ Finset.range L, if m % r = i.1 then f m * b ^ i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.zero_add, Nat.mod_eq_of_lt i.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single ⟨m % r, Nat.mod_lt _ hr⟩]
    · simp
    · intro j _ hjne
      have hne : m % r ≠ j.1 := fun h => hjne (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [hstep2] at hstep1

/-- **Part 1 (Main Theorem B) — Complete `𝔽_{p^r}` Shift-Annihilation Dichotomy**:
Over any finite field `K` of cardinality `p ^ r` (`p` prime) and any `d : ℕ`,
a monic shift-annihilator of degree `d` exists over `K` if and only if some Frobenius
rotation of the strided digit-sum vector `stridedDigitSum p r d` has base-`p` weight
at most `p ^ r - 1`. (Note `1 ≤ r` follows automatically from `Fintype.card K = p ^ r`
since every field has cardinality `≥ 2`.)
This completely resolves the monomial computability / existence half (`t_min(d; 𝔽_{p^r}) < ∞`)
of Donahue's Open Problem `O3`. -/
theorem exists_shiftAnnihilator_finiteField_iff
    {K : Type*} [Field K] [Fintype K]
    {p r d : ℕ} [hp : Fact p.Prime] (hcard : Fintype.card K = p ^ r) :
    (∃ (A : Finset K) (c : K → K), IsShiftAnnihilator d (1 : K) A c) ↔
      ∃ k : Fin r, rotatedWeight p (stridedDigitSum p r d) k ≤ p ^ r - 1 := by
  classical
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
    rw [hcard, hr0, pow_zero] at h1lt
    omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor
    · intro _
      refine ⟨⟨0, hr⟩, ?_⟩
      simp [rotatedWeight, stridedDigitSum]
    · intro _
      refine ⟨{0}, fun _ => 1, ?_, by simp⟩
      intro k hk
      exact absurd hk (Nat.not_lt_zero k)
  have : CharP K p := charP_of_card_eq_prime_pow hp.out hcard
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpr_ge : 2 ≤ p ^ r := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
  -- Step 1: Equivalence between existence of a shift-annihilator over K and absence of a
  -- proper Lucas-nonzero k < d with k ≡ d [MOD (p^r - 1)].
  have hstep1 :
      (∃ (A : Finset K) (c : K → K), IsShiftAnnihilator d (1 : K) A c) ↔
        ¬ ∃ k : ℕ, 0 < k ∧ k < d ∧ ¬ p ∣ d.choose k ∧ (p ^ r - 1) ∣ (d - k) := by
    constructor
    · rintro ⟨A, c, hlow, htop⟩ ⟨k, hk_pos, hk_lt, hndvd, hdvd⟩
      have hpow_eq : ∀ a : K, a ^ k = a ^ d := by
        intro a
        by_cases ha : a = 0
        · rw [ha, zero_pow (by omega), zero_pow (by omega)]
        · obtain ⟨q, hq⟩ := hdvd
          have hd_eq : d = k + (p ^ r - 1) * q := by omega
          rw [hd_eq, pow_add, pow_mul]
          have hflt : a ^ (p ^ r - 1) = 1 := by
            rw [← hcard]
            exact FiniteField.pow_card_sub_one_eq_one a ha
          rw [hflt, one_pow, mul_one]
      have hsum_eq : ∑ a ∈ A, c a * a ^ k = 1 := by
        calc ∑ a ∈ A, c a * a ^ k = ∑ a ∈ A, c a * a ^ d :=
              Finset.sum_congr rfl fun a _ => by rw [hpow_eq a]
          _ = 1 := htop
      have hzero := hlow k hk_lt
      rw [hsum_eq, mul_one] at hzero
      exact hndvd ((CharP.cast_eq_zero_iff K p (d.choose k)).1 hzero)
    · intro hno
      let c : K → K := fun a =>
        if a = 0 then -(∑ x ∈ Finset.univ.erase (0 : K), -(x ^ d)⁻¹) else -(a ^ d)⁻¹
      refine ⟨Finset.univ, c, ?_, ?_⟩
      · intro k hk_lt
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · suffices hsum0 : ∑ a : K, c a * a ^ 0 = 0 by rw [hsum0, mul_zero]
          simp only [pow_zero, mul_one]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
          have hc0 : c 0 = -(∑ x ∈ Finset.univ.erase (0 : K), -(x ^ d)⁻¹) := by simp [c]
          have hrest : ∑ x ∈ Finset.univ.erase (0 : K), c x =
              ∑ x ∈ Finset.univ.erase (0 : K), -(x ^ d)⁻¹ := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [c, Finset.ne_of_mem_erase hx]
          rw [hc0, hrest, neg_add_cancel]
        · by_cases hdvd_ch : p ∣ d.choose k
          · have hch0 : (d.choose k : K) = 0 := (CharP.cast_eq_zero_iff K p (d.choose k)).2 hdvd_ch
            rw [hch0, zero_mul]
          · suffices hsum0 : ∑ a : K, c a * a ^ k = 0 by rw [hsum0, mul_zero]
            have hndvd : ¬ (p ^ r - 1) ∣ (d - k) := fun hdiv =>
              hno ⟨k, hk_pos, hk_lt, hdvd_ch, hdiv⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
            rw [zero_pow (by omega), mul_zero, zero_add]
            have hrest : ∑ x ∈ Finset.univ.erase (0 : K), c x * x ^ k =
                -(∑ u : Kˣ, ((u : K) ^ d)⁻¹ * (u : K) ^ k) := by
              have h1 : ∑ x ∈ Finset.univ.erase (0 : K), c x * x ^ k =
                  ∑ x ∈ Finset.univ.erase (0 : K), -((x ^ d)⁻¹ * x ^ k) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                simp [c, Finset.ne_of_mem_erase hx]
              rw [h1, Finset.sum_neg_distrib]
              congr 1
              refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
                (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
              · intro x₁ hx₁ x₂ hx₂ h
                exact congr_arg (fun u : Kˣ => (u : K)) h
              · intro u _
                exact ⟨(u : K), Finset.mem_erase.2 ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
            rw [hrest, neg_eq_zero]
            obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
            have hord : orderOf g = p ^ r - 1 := by
              rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
                Fintype.card_units, hcard]
            have hgn : (g : K) ^ (d - k) ≠ 1 := by
              intro h1
              have hgu : g ^ (d - k) = 1 := Units.ext (by simpa using h1)
              have hdvd_ord : orderOf g ∣ (d - k) := orderOf_dvd_of_pow_eq_one hgu
              rw [hord] at hdvd_ord
              exact hndvd hdvd_ord
            let S : K := ∑ u : Kˣ, ((u : K) ^ d)⁻¹ * (u : K) ^ k
            have hmulS : ((g : K) ^ (d - k))⁻¹ * S = S := by
              change ((g : K) ^ (d - k))⁻¹ * ∑ u : Kˣ, ((u : K) ^ d)⁻¹ * (u : K) ^ k =
                ∑ u : Kˣ, ((u : K) ^ d)⁻¹ * (u : K) ^ k
              rw [Finset.mul_sum]
              have hterm : ∀ u : Kˣ,
                  ((g : K) ^ (d - k))⁻¹ * (((u : K) ^ d)⁻¹ * (u : K) ^ k) =
                    (((g * u : Kˣ) : K) ^ d)⁻¹ * ((g * u : Kˣ) : K) ^ k := by
                intro u
                have hgd : (g : K) ^ d = (g : K) ^ (d - k) * (g : K) ^ k := by
                  rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
                have hgk_ne : (g : K) ^ k ≠ 0 := pow_ne_zero k g.ne_zero
                have hgd_ne : (g : K) ^ (d - k) ≠ 0 := pow_ne_zero (d - k) g.ne_zero
                simp only [Units.val_mul, mul_pow, mul_inv, hgd]
                field_simp
              rw [Finset.sum_congr rfl fun u _ => hterm u]
              exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
            have hfactor : (((g : K) ^ (d - k))⁻¹ - 1) * S = 0 := by
              rw [sub_mul, one_mul, hmulS, sub_self]
            have hne0 : ((g : K) ^ (d - k))⁻¹ - 1 ≠ 0 := by
              intro h0
              have hinv1 : ((g : K) ^ (d - k))⁻¹ = 1 := sub_eq_zero.1 h0
              exact hgn (inv_eq_one.1 hinv1)
            exact (mul_eq_zero.1 hfactor).resolve_left hne0
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
        rw [zero_pow (by omega), mul_zero, zero_add]
        have hterm : ∀ x ∈ Finset.univ.erase (0 : K), c x * x ^ d = -1 := by
          intro x hx
          have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
          simp only [c, hx0, ↓reduceIte, neg_mul]
          rw [inv_mul_cancel₀ (pow_ne_zero d hx0)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hcard, nsmul_eq_mul, mul_neg_one]
        have hpr0 : ((p ^ r : ℕ) : K) = 0 := by
          rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow (by omega)]
        have hsub : ((p ^ r - 1 : ℕ) : K) + ((1 : ℕ) : K) = ((p ^ r : ℕ) : K) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
        rw [Nat.cast_one, hpr0] at hsub
        have hneg1 : ((p ^ r - 1 : ℕ) : K) = -1 := eq_neg_of_add_eq_zero_left hsub
        rw [hneg1, neg_neg]
  -- Step 2: Equivalence between proper Lucas-nonzero k < d with (p^r - 1) ∣ (d - k)
  -- and proper sub-vector e ≤ stridedDigitSum p r d with (p^r - 1) ∣ rotatedWeight p e 0.
  have hstep2 :
      (∃ k : ℕ, 0 < k ∧ k < d ∧ ¬ p ∣ d.choose k ∧ (p ^ r - 1) ∣ (d - k)) ↔
        ∃ e : Fin r → ℕ,
          (∀ i, e i ≤ stridedDigitSum p r d i) ∧ (∃ i, 0 < e i) ∧
          (∃ i, e i < stridedDigitSum p r d i) ∧
          (p ^ r - 1) ∣ rotatedWeight p e ⟨0, hr⟩ := by
    let L := (Nat.digits p d).length
    constructor
    · rintro ⟨k, hk_pos, hk_lt, hndvd, hdvd⟩
      have hkle : ∀ m, k / p ^ m % p ≤ d / p ^ m % p :=
        (not_dvd_choose_iff_digits_le d k).1 hndvd
      let δ : ℕ → ℕ := fun m => d / p ^ m % p - k / p ^ m % p
      have hsub_eq : d - k = ∑ m ∈ Finset.range L, δ m * p ^ m := by
        have hd_eq : d = ∑ m ∈ Finset.range L, (d / p ^ m % p) * p ^ m := by
          calc d = ∑ m ∈ Finset.range L, ((Nat.digits p d).getD m 0) * p ^ m :=
                eq_sum_digits_pow (b := p) d
            _ = ∑ m ∈ Finset.range L, (d / p ^ m % p) * p ^ m :=
                Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
        have hk_eq : k = ∑ m ∈ Finset.range L, (k / p ^ m % p) * p ^ m := by
          have hkL : (Nat.digits p k).length ≤ L := Nat.le_length_digits_le p k d hk_lt.le
          calc k = ∑ m ∈ Finset.range (Nat.digits p k).length, ((Nat.digits p k).getD m 0) * p ^ m :=
                eq_sum_digits_pow (b := p) k
            _ = ∑ m ∈ Finset.range (Nat.digits p k).length, (k / p ^ m % p) * p ^ m :=
                Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
            _ = ∑ m ∈ Finset.range L, (k / p ^ m % p) * p ^ m := by
                refine Finset.sum_subset (Finset.range_mono hkL) fun m _ hnot => ?_
                rw [Finset.mem_range] at hnot
                push Not at hnot
                rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod, zero_mul]
        have hsum_add : (∑ m ∈ Finset.range L, δ m * p ^ m) + k = d := by
          rw [hk_eq, hd_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← add_mul, Nat.sub_add_cancel (hkle m)]
        omega
      let e : Fin r → ℕ := fun j => ∑ m ∈ Finset.range L, if m % r = j.1 then δ m else 0
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs
        · rw [digits_getD_eq_div_mod hp2]; exact Nat.sub_le _ _
        · exact le_rfl
      · by_contra hno_pos
        push Not at hno_pos
        have hδ0 : ∀ m < L, δ m = 0 := by
          intro m hm
          let j : Fin r := ⟨m % r, Nat.mod_lt _ hr⟩
          have hj0 : e j = 0 := Nat.le_zero.1 (hno_pos j)
          have hterm_le : δ m ≤ e j := by
            have := Finset.single_le_sum (f := fun x => if x % r = j.1 then δ x else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hm)
            simpa [j] using this
          omega
        have hdk0 : d - k = 0 := by
          rw [hsub_eq]
          exact Finset.sum_eq_zero fun m hm => by rw [hδ0 m (Finset.mem_range.1 hm), zero_mul]
        omega
      · by_contra hno_lt
        push Not at hno_lt
        have heq_all : ∀ j : Fin r, e j = stridedDigitSum p r d j := fun j =>
          le_antisymm (Finset.sum_le_sum fun m _ => by
            split_ifs
            · rw [digits_getD_eq_div_mod hp2]; exact Nat.sub_le _ _
            · exact le_rfl) (hno_lt j)
        have hkm0 : ∀ m < L, k / p ^ m % p = 0 := by
          intro m hm
          let j : Fin r := ⟨m % r, Nat.mod_lt _ hr⟩
          have hsum_eq := heq_all j
          have hle_each : ∀ x ∈ Finset.range L,
              (if x % r = j.1 then δ x else 0) ≤
              (if x % r = j.1 then (Nat.digits p d).getD x 0 else 0) := fun x _ => by
            split_ifs
            · rw [digits_getD_eq_div_mod hp2]; exact Nat.sub_le _ _
            · exact le_rfl
          have hterm_eq : (if m % r = j.1 then δ m else 0) =
              (if m % r = j.1 then (Nat.digits p d).getD m 0 else 0) := by
            by_contra hne
            have hlt_m : (if m % r = j.1 then δ m else 0) <
                (if m % r = j.1 then (Nat.digits p d).getD m 0 else 0) :=
              lt_of_le_of_ne (hle_each m (Finset.mem_range.2 hm)) hne
            have hsum_lt := Finset.sum_lt_sum hle_each ⟨m, Finset.mem_range.2 hm, hlt_m⟩
            exact ne_of_lt hsum_lt hsum_eq
          simp only [j, ↓reduceIte, digits_getD_eq_div_mod hp2] at hterm_eq
          have hkle_m := hkle m
          dsimp only [δ] at hterm_eq
          omega
        have hk0 : k = 0 := by
          have hkL : (Nat.digits p k).length ≤ L := Nat.le_length_digits_le p k d hk_lt.le
          rw [eq_sum_digits_pow (b := p) k]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [digits_getD_eq_div_mod hp2, hkm0 m (lt_of_lt_of_le (Finset.mem_range.1 hm) hkL), zero_mul]
        omega
      · have hmod := pow_modEq_rotatedWeight_zero hp2 hr L δ
        rw [← hsub_eq] at hmod
        rwa [Nat.dvd_iff_mod_eq_zero, ← hmod, ← Nat.dvd_iff_mod_eq_zero]
    · rintro ⟨e, he_le, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, hdvd⟩
      have hclass : ∀ j : Fin r,
          ∃ g : ℕ → ℕ,
            (∀ m ∈ (Finset.range L).filter (fun m => m % r = j.1), g m ≤ (Nat.digits p d).getD m 0) ∧
            ∑ m ∈ (Finset.range L).filter (fun m => m % r = j.1), g m = e j := by
        intro j
        apply exists_sub_le_sum
        have hsum_eq :
            ∑ m ∈ (Finset.range L).filter (fun m => m % r = j.1), (Nat.digits p d).getD m 0 =
              stridedDigitSum p r d j := by
          unfold stridedDigitSum
          rw [Finset.sum_filter]
        rw [hsum_eq]
        exact he_le j
      choose G hG_le hG_sum using hclass
      let δ : ℕ → ℕ := fun m => G ⟨m % r, Nat.mod_lt _ hr⟩ m
      have hδ_le : ∀ m < L, δ m ≤ (Nat.digits p d).getD m 0 := by
        intro m hm
        exact hG_le ⟨m % r, Nat.mod_lt _ hr⟩ m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, rfl⟩)
      let kdig : ℕ → ℕ := fun m => (Nat.digits p d).getD m 0 - δ m
      let k : ℕ := ∑ m ∈ Finset.range L, kdig m * p ^ m
      let ed : ℕ := ∑ m ∈ Finset.range L, δ m * p ^ m
      have hk_add_ed : k + ed = d := by
        rw [eq_sum_digits_pow (b := p) d, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← add_mul, Nat.sub_add_cancel (hδ_le m (Finset.mem_range.1 hm))]
      have hδ_class : ∀ j : Fin r,
          (∑ m ∈ Finset.range L, if m % r = j.1 then δ m else 0) = e j := by
        intro j
        rw [← Finset.sum_filter]
        have hcongr : ∑ m ∈ (Finset.range L).filter (fun m => m % r = j.1), δ m =
            ∑ m ∈ (Finset.range L).filter (fun m => m % r = j.1), G j m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmj : (⟨m % r, Nat.mod_lt _ hr⟩ : Fin r) = j :=
            Fin.ext (Finset.mem_filter.1 hm).2
          simp [δ, hmj]
        rw [hcongr, hG_sum j]
      have hed_pos : 0 < ed := by
        have hsum_pos : 0 < ∑ m ∈ (Finset.range L).filter (fun m => m % r = i₀.1), G i₀ m := by
          rw [hG_sum i₀]; exact hi₀
        obtain ⟨m, hm_mem, hm_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
        have hmL : m < L := Finset.mem_range.1 (Finset.mem_filter.1 hm_mem).1
        have hmi : (⟨m % r, Nat.mod_lt _ hr⟩ : Fin r) = i₀ :=
          Fin.ext (Finset.mem_filter.1 hm_mem).2
        have hδm_pos : 0 < δ m := by
          have : δ m = G i₀ m := by simp [δ, hmi]
          rw [this]; exact Nat.pos_of_ne_zero hm_pos
        exact lt_of_lt_of_le (Nat.mul_pos hδm_pos (Nat.pow_pos hp.out.pos))
          (Finset.single_le_sum (f := fun x => δ x * p ^ x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hmL))
      have hk_pos : 0 < k := by
        have hsum_lt : ∑ m ∈ (Finset.range L).filter (fun m => m % r = i₁.1), G i₁ m <
            ∑ m ∈ (Finset.range L).filter (fun m => m % r = i₁.1), (Nat.digits p d).getD m 0 := by
          rw [hG_sum i₁]
          have hstr : ∑ m ∈ (Finset.range L).filter (fun m => m % r = i₁.1), (Nat.digits p d).getD m 0 =
              stridedDigitSum p r d i₁ := by
            unfold stridedDigitSum; rw [Finset.sum_filter]
          rw [hstr]; exact hi₁
        have hex : ∃ m ∈ (Finset.range L).filter (fun m => m % r = i₁.1),
            G i₁ m < (Nat.digits p d).getD m 0 := by
          by_contra hall
          push Not at hall
          have hge := Finset.sum_le_sum hall
          omega
        obtain ⟨m, hm_mem, hm_lt⟩ := hex
        have hmL : m < L := Finset.mem_range.1 (Finset.mem_filter.1 hm_mem).1
        have hmi : (⟨m % r, Nat.mod_lt _ hr⟩ : Fin r) = i₁ :=
          Fin.ext (Finset.mem_filter.1 hm_mem).2
        have hkdig_pos : 0 < kdig m := by
          have : δ m = G i₁ m := by simp [δ, hmi]
          dsimp [kdig]; omega
        exact lt_of_lt_of_le (Nat.mul_pos hkdig_pos (Nat.pow_pos hp.out.pos))
          (Finset.single_le_sum (f := fun x => kdig x * p ^ x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hmL))
      have hndvd_ch : ¬ p ∣ d.choose k := by
        rw [not_dvd_choose_iff_digits_le]
        intro m
        have hkdig_lt : ∀ x < L, kdig x < p := fun x _ =>
          lt_of_le_of_lt (Nat.sub_le _ _) (digits_getD_lt_base hp2 d x)
        rw [sum_digits_div_pow_mod hp2 kdig hkdig_lt m]
        split_ifs with hmL
        · rw [← digits_getD_eq_div_mod hp2]
          exact Nat.sub_le _ _
        · exact Nat.zero_le _
      have hdvd_sub : (p ^ r - 1) ∣ (d - k) := by
        have hsub : d - k = ed := by omega
        rw [hsub]
        have hmod := pow_modEq_rotatedWeight_zero hp2 hr L δ
        have hfun : (fun j : Fin r => ∑ m ∈ Finset.range L, if m % r = j.1 then δ m else 0) = e :=
          funext hδ_class
        rw [hfun] at hmod
        rwa [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
      exact ⟨k, hk_pos, by omega, hndvd_ch, hdvd_sub⟩
  -- Step 3: Combine Steps 1, 2, and the Frobenius–Simplex Zero-Sum Theorem!
  rw [hstep1, hstep2]
  have htfae := frobenius_simplex_zeroSum_tfae hp2 hr (stridedDigitSum p r d)
  have h13 := htfae.out 1 3
  rw [h13]
  push Not
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-! ## Section 3: Part 2 — Polarized Multilinear Identity, Universal Lower Bound, & Rigid Affine-Subfield Classification -/

/-- Auxiliary list repeating digit position `m` with multiplicity equal to the `m`-th digit. -/
private def digitExponentsListAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, a :: t => List.replicate a m ++ digitExponentsListAux (m + 1) t

private lemma digitExponentsListAux_length (m : ℕ) (L : List ℕ) :
    (digitExponentsListAux m L).length = L.sum := by
  induction L generalizing m with
  | nil => simp [digitExponentsListAux]
  | cons a t ih =>
    simp [digitExponentsListAux, ih]

private lemma digitExponentsListAux_count (m : ℕ) (L : List ℕ) (k : ℕ) :
    (digitExponentsListAux m L).count k = if k < m then 0 else L.getD (k - m) 0 := by
  induction L generalizing m with
  | nil => simp [digitExponentsListAux]
  | cons a t ih =>
    simp only [digitExponentsListAux, List.count_append, List.count_replicate, ih]
    by_cases hkm : k < m
    · have hkm1 : k < m + 1 := by omega
      have hne : m ≠ k := by omega
      simp [hkm, hkm1, hne]
    · by_cases heq : k = m
      · subst heq
        simp
      · have hgt : ¬ k < m + 1 := by omega
        have hne : m ≠ k := fun h => heq h.symm
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        simp [hkm, hgt, hne, hsub]

private lemma digitExponentsListAux_lt (m : ℕ) (L : List ℕ) {x : ℕ}
    (hx : x ∈ digitExponentsListAux m L) : x < m + L.length := by
  induction L generalizing m with
  | nil => simp [digitExponentsListAux] at hx
  | cons a t ih =>
    simp only [digitExponentsListAux, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hmem
    · simp
    · have := ih (m + 1) hmem
      simp only [List.length_cons]
      omega

/-- The exponent sequence `e : Fin (digitSum p d) → ℕ` listing each base-`p` digit position `m`
of `d` with multiplicity equal to the `m`-th base-`p` digit of `d`. -/
def digitExponents (p d : ℕ) (i : Fin (digitSum p d)) : ℕ :=
  (digitExponentsListAux 0 (Nat.digits p d))[i.1]'(by
    rw [digitExponentsListAux_length]; exact i.2)

private lemma digitExponents_lt_digits_length (p d : ℕ) (i : Fin (digitSum p d)) :
    digitExponents p d i < (Nat.digits p d).length := by
  have hmem : digitExponents p d i ∈ digitExponentsListAux 0 (Nat.digits p d) :=
    List.getElem_mem _
  simpa using digitExponentsListAux_lt 0 (Nat.digits p d) hmem

private lemma card_filter_digitExponents_eq (p d m : ℕ) :
    (Finset.univ.filter (fun i : Fin (digitSum p d) => digitExponents p d i = m)).card =
      (Nat.digits p d).getD m 0 := by
  let L := digitExponentsListAux 0 (Nat.digits p d)
  have hlen : L.length = digitSum p d := digitExponentsListAux_length 0 (Nat.digits p d)
  have hcount : L.count m = (Nat.digits p d).getD m 0 := by
    simpa using digitExponentsListAux_count 0 (Nat.digits p d) m
  rw [← hcount]
  have hlist : ∀ (xs : List ℕ),
      (Finset.univ.filter (fun i : Fin xs.length => xs[i.1]'i.2 = m)).card = xs.count m := by
    intro xs
    induction xs with
    | nil => simp
    | cons a t ih =>
      rw [List.count_cons]
      have hsplit :
          (Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t)[i.1]'i.2 = m)).card =
            (if a = m then 1 else 0) +
            (Finset.univ.filter (fun i : Fin t.length => t[i.1]'i.2 = m)).card := by
        let S := Finset.univ.filter (fun i : Fin (t.length + 1) => (a :: t)[i.1]'i.2 = m)
        let S' := Finset.univ.filter (fun i : Fin t.length => t[i.1]'i.2 = m)
        have h0 : S = (if a = m then {0} else ∅) ∪ S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk]
            have hnot : ¬ ∃ j : Fin t.length, t[j.1]'j.2 = m ∧ j.succ = 0 := by
              rintro ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
            split_ifs with ham <;> simp [ham]
          · simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk]
            have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
            split_ifs with ham <;> simp [hne0]
        have hdisj : Disjoint (if a = m then ({0} : Finset (Fin (t.length + 1))) else ∅)
            (S'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          split_ifs
          · rw [Finset.disjoint_singleton_left, Finset.mem_map]
            rintro ⟨j, _, hj⟩
            exact Fin.succ_ne_zero j hj
          · exact Finset.disjoint_empty_left _
        change S.card = (if a = m then 1 else 0) + S'.card
        rw [h0, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        split_ifs <;> simp
      rw [← ih, hsplit]
      by_cases ham : a = m
      · simp [ham, Nat.add_comm]
      · have hbeq : (a == m) = false := beq_false_of_ne ham
        simp [ham, hbeq]
  have heq_card :
      (Finset.univ.filter (fun i : Fin (digitSum p d) => digitExponents p d i = m)).card =
        (Finset.univ.filter (fun i : Fin L.length => L[i.1]'i.2 = m)).card := by
    refine Finset.card_bij (fun i _ => ⟨i.1, hlen.symm ▸ i.2⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro j hj
      refine ⟨⟨j.1, hlen ▸ j.2⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
  rw [heq_card, hlist L]

private lemma sum_pow_digitExponents_subset {p d : ℕ}
    (T : Finset (Fin (digitSum p d))) :
    ∑ i ∈ T, p ^ digitExponents p d i =
      ∑ m ∈ Finset.range (Nat.digits p d).length,
        (T.filter (fun i => digitExponents p d i = m)).card * p ^ m := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := T) (t := Finset.range (Nat.digits p d).length)
    (g := digitExponents p d) (f := fun i => p ^ digitExponents p d i)
    (fun i _ => Finset.mem_range.2 (digitExponents_lt_digits_length p d i))
  rw [← hfib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hconst : ∑ i ∈ T.filter (fun i => digitExponents p d i = m), p ^ digitExponents p d i =
      ∑ _i ∈ T.filter (fun i => digitExponents p d i = m), p ^ m :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]

private lemma sum_pow_digitExponents_univ {p d : ℕ} :
    ∑ i : Fin (digitSum p d), p ^ digitExponents p d i = d := by
  rw [sum_pow_digitExponents_subset Finset.univ]
  conv_rhs => rw [eq_sum_digits_pow (b := p) d]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [card_filter_digitExponents_eq]

private lemma sum_pow_digitExponents_lt_of_ne_univ {p d : ℕ} (hp2 : 2 ≤ p)
    {T : Finset (Fin (digitSum p d))} (hT : T ≠ Finset.univ) :
    ∑ i ∈ T, p ^ digitExponents p d i < d := by
  have hd_eq : ∑ i : Fin (digitSum p d), p ^ digitExponents p d i = d :=
    sum_pow_digitExponents_univ
  have hss : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, hT⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_of_ssubset hss
  have hpos : 0 < p ^ digitExponents p d i₀ := Nat.pow_pos (by omega)
  have hsum_sdiff : (∑ i ∈ T, p ^ digitExponents p d i) +
      (∑ i ∈ Finset.univ \ T, p ^ digitExponents p d i) =
      ∑ i : Fin (digitSum p d), p ^ digitExponents p d i :=
    Finset.sum_add_sum_compl T _
  have hsdiff_pos : 0 < ∑ i ∈ Finset.univ \ T, p ^ digitExponents p d i :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun i => p ^ digitExponents p d i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨Finset.mem_univ i₀, hi₀⟩))
  omega

private lemma not_dvd_choose_sum_pow_digitExponents {p d : ℕ} [hp : Fact p.Prime]
    (T : Finset (Fin (digitSum p d))) :
    ¬ p ∣ d.choose (∑ i ∈ T, p ^ digitExponents p d i) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [not_dvd_choose_iff_digits_le, sum_pow_digitExponents_subset T]
  intro m
  let f : ℕ → ℕ := fun x => (T.filter (fun i => digitExponents p d i = x)).card
  have hf_le : ∀ x, f x ≤ (Nat.digits p d).getD x 0 := fun x => by
    calc f x ≤ (Finset.univ.filter (fun i : Fin (digitSum p d) => digitExponents p d i = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
      _ = (Nat.digits p d).getD x 0 := card_filter_digitExponents_eq p d x
  have hf_lt : ∀ x < (Nat.digits p d).length, f x < p := fun x _ =>
    lt_of_le_of_lt (hf_le x) (digits_getD_lt_base hp2 d x)
  rw [sum_digits_div_pow_mod hp2 f hf_lt m]
  split_ifs with hm
  · rw [← digits_getD_eq_div_mod hp2]; exact hf_le m
  · exact Nat.zero_le _

/-- **Polarized Multilinear Shift-Annihilator Identity**:
Over ANY field `K` of prime characteristic `p`, any monic shift-annihilator `(A, c)` of degree `d`
satisfies the exact multilinear evaluation identity
`∑ a ∈ A, c a * ∏ i : Fin (digitSum p d), (u i + a ^ (p ^ digitExponents p d i)) = 1`
for every vector `u : Fin (digitSum p d) → K`. -/
theorem polarized_shiftAnnihilator_identity
    {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {d : ℕ} {A : Finset K} {c : K → K} (h : IsShiftAnnihilator d (1 : K) A c)
    (u : Fin (digitSum p d) → K) :
    ∑ a ∈ A, c a * ∏ i : Fin (digitSum p d), (u i + a ^ (p ^ digitExponents p d i)) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hexpand : ∀ a : K,
      ∏ i : Fin (digitSum p d), (u i + a ^ (p ^ digitExponents p d i)) =
        ∑ T : Finset (Fin (digitSum p d)),
          (∏ i ∈ Tᶜ, u i) * a ^ (∑ i ∈ T, p ^ digitExponents p d i) := by
    intro a
    have hcomm : ∏ i : Fin (digitSum p d), (u i + a ^ (p ^ digitExponents p d i)) =
        ∏ i : Fin (digitSum p d), (a ^ (p ^ digitExponents p d i) + u i) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Fintype.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, mul_comm]
  calc ∑ a ∈ A, c a * ∏ i : Fin (digitSum p d), (u i + a ^ (p ^ digitExponents p d i))
      = ∑ a ∈ A, ∑ T : Finset (Fin (digitSum p d)),
          (∏ i ∈ Tᶜ, u i) * (c a * a ^ (∑ i ∈ T, p ^ digitExponents p d i)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hexpand a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
    _ = ∑ T : Finset (Fin (digitSum p d)),
          (∏ i ∈ Tᶜ, u i) * ∑ a ∈ A, c a * a ^ (∑ i ∈ T, p ^ digitExponents p d i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => by rw [Finset.mul_sum]
    _ = (∏ i ∈ (Finset.univ : Finset (Fin (digitSum p d)))ᶜ, u i) *
          ∑ a ∈ A, c a * a ^ (∑ i : Fin (digitSum p d), p ^ digitExponents p d i) := by
        rw [Finset.sum_eq_single Finset.univ]
        · intro T _ hTne
          have hlt : ∑ i ∈ T, p ^ digitExponents p d i < d :=
            sum_pow_digitExponents_lt_of_ne_univ hp2 hTne
          have hndvd : ¬ p ∣ d.choose (∑ i ∈ T, p ^ digitExponents p d i) :=
            not_dvd_choose_sum_pow_digitExponents T
          have hch_ne : (d.choose (∑ i ∈ T, p ^ digitExponents p d i) : K) ≠ 0 := by
            intro h0
            exact hndvd ((CharP.cast_eq_zero_iff K p _).1 h0)
          have hsum0 : ∑ a ∈ A, c a * a ^ (∑ i ∈ T, p ^ digitExponents p d i) = 0 :=
            (mul_eq_zero.1 (h.1 _ hlt)).resolve_left hch_ne
          rw [hsum0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    _ = 1 := by
        rw [compl_univ, Finset.prod_empty, one_mul, sum_pow_digitExponents_univ, h.2]

/-- **Part 2 (Main Theorem A) — Universal Lower Bound**:
Over ANY field `K` of prime characteristic `p` and any `d : ℕ`, every monic shift-annihilator
`(A, c)` of degree `d` satisfies `digitSum p d + 1 ≤ A.card`. -/
theorem digitSum_add_one_le_card_of_isShiftAnnihilator
    {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {d : ℕ} {A : Finset K} {c : K → K} (h : IsShiftAnnihilator d (1 : K) A c) :
    digitSum p d + 1 ≤ A.card := by
  classical
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have htop := h.2
    rw [hne, Finset.sum_empty] at htop
    exact zero_ne_one htop
  obtain ⟨a₀, ha₀⟩ := hAne
  have htr := h.translate (-a₀)
  let A' := A.image (· + -a₀)
  let c' := fun b => c (b - -a₀)
  have hcardA' : A'.card = A.card :=
    Finset.card_image_of_injective A (fun x y hxy => add_right_cancel hxy)
  have h0A' : (0 : K) ∈ A' := Finset.mem_image.2 ⟨a₀, ha₀, add_neg_cancel a₀⟩
  let B := A'.erase 0
  have hcardB : A'.card = B.card + 1 := (Finset.card_erase_add_one h0A').symm
  rw [← hcardA', hcardB]
  suffices hle : digitSum p d ≤ B.card by omega
  by_contra hlt
  push Not at hlt
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let u : Fin (digitSum p d) → K := fun i =>
    if hi : i.1 < B.card then -((eB ⟨i.1, hi⟩ : K) ^ (p ^ digitExponents p d i)) else 0
  have hid := polarized_shiftAnnihilator_identity htr u
  have hzero : ∑ a ∈ A', c' a * ∏ i : Fin (digitSum p d),
      (u i + a ^ (p ^ digitExponents p d i)) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    suffices hprod : ∏ i : Fin (digitSum p d), (u i + a ^ (p ^ digitExponents p d i)) = 0 by
      rw [hprod, mul_zero]
    by_cases ha0 : a = 0
    · let i₀ : Fin (digitSum p d) := ⟨B.card, hlt⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hu0 : u i₀ = 0 := by simp [u, i₀]
      rw [hu0, ha0, zero_pow (Nat.pow_pos hp.out.pos).ne', add_zero]
    · have haB : a ∈ B := Finset.mem_erase.2 ⟨ha0, ha⟩
      let j : Fin B.card := eB.symm ⟨a, haB⟩
      let i₀ : Fin (digitSum p d) := ⟨j.1, lt_trans j.2 hlt⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hu : u i₀ = -(a ^ (p ^ digitExponents p d i₀)) := by
        simp only [u, i₀, j.2, ↓reduceDIte]
        have heq : (eB ⟨j.1, j.2⟩ : K) = a := by
          have : (⟨j.1, j.2⟩ : Fin B.card) = j := Fin.ext rfl
          rw [this]
          exact congr_arg Subtype.val (eB.apply_symm_apply ⟨a, haB⟩)
        rw [heq]
      rw [hu, neg_add_cancel]
  rw [hzero] at hid
  exact zero_ne_one hid

/-- Injectivity of iterated Frobenius `x ↦ x ^ (p ^ n)` in prime characteristic `p`. -/
private lemma frobenius_pow_injective {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (n : ℕ) : Function.Injective (fun x : K => x ^ (p ^ n)) := by
  induction n with
  | zero =>
    intro x y hxy
    simpa using hxy
  | succ n ih =>
    intro x y hxy
    dsimp only at hxy
    apply ih
    have hsub : (x ^ (p ^ n) - y ^ (p ^ n)) ^ p = 0 := by
      rw [sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ, hxy, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hsub)

/-- Closure of `{n : ℕ | x ^ (p ^ n) = x}` under `Nat.gcd` in prime characteristic `p`. -/
private lemma pow_prime_pow_gcd_eq_self {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] (x : K) :
    ∀ a b : ℕ, x ^ (p ^ a) = x → x ^ (p ^ b) = x → x ^ (p ^ Nat.gcd a b) = x := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    intro ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simpa using hb
    · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · simpa using ha
      · by_cases hab : a ≤ b
        · have hba : x ^ (p ^ (b - a)) = x := by
            apply frobenius_pow_injective (p := p) a
            dsimp only
            rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab, hb, ha]
          have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
            conv_lhs => rw [← Nat.sub_add_cancel hab]
            rw [Nat.gcd_add_self_right]
          rw [hgcd]
          exact ih (a + (b - a)) (by omega) a (b - a) rfl ha hba
        · push Not at hab
          have hab' : x ^ (p ^ (a - b)) = x := by
            apply frobenius_pow_injective (p := p) b
            dsimp only
            rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le, ha, hb]
          have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
            conv_lhs => rw [← Nat.sub_add_cancel hab.le]
            rw [Nat.gcd_add_self_left]
          rw [hgcd]
          exact ih ((a - b) + b) (by omega) (a - b) b rfl hab' hb

private lemma pow_prime_pow_finset_gcd_eq_self {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (x : K)
    (hx : ∀ i ∈ S, x ^ (p ^ f i) = x) :
    x ^ (p ^ S.gcd f) = x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.gcd_insert]
    exact pow_prime_pow_gcd_eq_self x (f a) (S.gcd f)
      (hx a (Finset.mem_insert_self a S))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private lemma digitSpacingGCD_pos_of_two_le {p d : ℕ} (hpos : 2 ≤ (digitPositions p d).card) :
    0 < digitSpacingGCD p d := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < (digitPositions p d).card)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hdvd : digitSpacingGCD p d ∣ (j - i) := by
      unfold digitSpacingGCD
      exact Finset.gcd_dvd (b := (i, j)) (f := fun ij : ℕ × ℕ => ij.2 - ij.1) (Finset.mem_product.2 ⟨hi, hj⟩)
    exact Nat.pos_of_dvd_of_pos hdvd (by omega)
  · have hdvd : digitSpacingGCD p d ∣ (i - j) := by
      unfold digitSpacingGCD
      exact Finset.gcd_dvd (b := (j, i)) (f := fun ij : ℕ × ℕ => ij.2 - ij.1) (Finset.mem_product.2 ⟨hj, hi⟩)
    exact Nat.pos_of_dvd_of_pos hdvd (by omega)

/-- **Part 2 (Main Theorem B) — Rigid Affine-Subfield Classification**:
Over ANY field `K` of prime characteristic `p`, if `d` has at least two nonzero base-`p`
digit positions and `(A, c)` achieves the sharp lower bound `A.card = digitSum p d + 1`,
then there exist an anchor shift `τ ∈ A` and a nonzero scale `lam : K` such that
every `a ∈ A` maps into the subfield `{x ∈ K | x ^ (p ^ g) = x}` via `a ↦ (a - τ) / lam`,
where `g = digitSpacingGCD p d`. -/
theorem minimal_shiftAnnihilator_affine_subfield
    {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {d : ℕ} {A : Finset K} {c : K → K}
    (hpos : 2 ≤ (digitPositions p d).card)
    (h : IsShiftAnnihilator d (1 : K) A c)
    (hcard : A.card = digitSum p d + 1) :
    ∃ τ ∈ A, ∃ lam : K, lam ≠ 0 ∧
      ∀ a ∈ A, ((a - τ) / lam) ^ (p ^ digitSpacingGCD p d) = (a - τ) / lam := by
  classical
  let s := digitSum p d
  have hs_ge : 2 ≤ s := by
    have hsub : (digitPositions p d).card ≤ s := by
      dsimp only [s]
      rw [digitSum_eq_sum_range]
      calc (digitPositions p d).card
          = ∑ _i ∈ digitPositions p d, 1 := by simp
        _ ≤ ∑ i ∈ digitPositions p d, (Nat.digits p d).getD i 0 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne := (Finset.mem_filter.1 hi).2
            omega
        _ ≤ ∑ i ∈ Finset.range (Nat.digits p d).length, (Nat.digits p d).getD i 0 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨τ, hτ⟩ := hAne
  have hBne : (A.erase τ).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem hτ]; omega
  obtain ⟨a₁, ha₁⟩ := hBne
  let lam : K := a₁ - τ
  have hlam : lam ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase ha₁)
  refine ⟨τ, hτ, lam, hlam, ?_⟩
  let A'' := A.image (fun a => (a - τ) / lam)
  let c'' := fun b => lam ^ d * c (lam * b + τ)
  have hA'' : IsShiftAnnihilator d (1 : K) A'' c'' := h.affine_field τ hlam
  have hinj : Function.Injective (fun a : K => (a - τ) / lam) := fun x y hxy => by
    have h1 := congr_arg (· * lam) hxy
    simp only [div_mul_cancel₀ _ hlam] at h1
    exact sub_left_inj.1 h1
  have hcardA'' : A''.card = s + 1 := by
    rw [Finset.card_image_of_injective A hinj, hcard]
  have h0A'' : (0 : K) ∈ A'' := Finset.mem_image.2 ⟨τ, hτ, by simp⟩
  have h1A'' : (1 : K) ∈ A'' :=
    Finset.mem_image.2 ⟨a₁, Finset.mem_of_mem_erase ha₁, div_self hlam⟩
  let B'' := A''.erase 0
  have hcardB'' : B''.card = s := by
    rw [Finset.card_erase_of_mem h0A'', hcardA'']; omega
  have h1B'' : (1 : K) ∈ B'' := Finset.mem_erase.2 ⟨one_ne_zero, h1A''⟩
  -- Key invariance: for ANY bijection σ : Fin s ≃ B'', c'' 0 * (-1)^s * ∏ i, (σ i)^(p^(e i)) = 1
  have hprod_inv : ∀ σ : Fin s ≃ B'',
      c'' 0 * (-1 : K) ^ s * ∏ i : Fin s, ((σ i : K) ^ (p ^ digitExponents p d i)) = 1 := by
    intro σ
    let u : Fin s → K := fun i => -((σ i : K) ^ (p ^ digitExponents p d i))
    have hid := polarized_shiftAnnihilator_identity hA'' u
    rw [← Finset.add_sum_erase _ _ h0A''] at hid
    have hrest0 : ∑ a ∈ B'', c'' a * ∏ i : Fin s, (u i + a ^ (p ^ digitExponents p d i)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      suffices hprod : ∏ i : Fin s, (u i + a ^ (p ^ digitExponents p d i)) = 0 by
        rw [hprod, mul_zero]
      let i₀ : Fin s := σ.symm ⟨a, ha⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have heq : (σ i₀ : K) = a := congr_arg Subtype.val (σ.apply_symm_apply ⟨a, ha⟩)
      simp [u, heq]
    rw [hrest0, add_zero] at hid
    have h0term : ∏ i : Fin s, (u i + (0 : K) ^ (p ^ digitExponents p d i)) =
        (-1 : K) ^ s * ∏ i : Fin s, ((σ i : K) ^ (p ^ digitExponents p d i)) := by
      have h1 : ∀ i : Fin s, u i + (0 : K) ^ (p ^ digitExponents p d i) =
          (-1 : K) * ((σ i : K) ^ (p ^ digitExponents p d i)) := by
        intro i
        rw [zero_pow (Nat.pow_pos hp.out.pos).ne', add_zero]
        simp [u]
      calc ∏ i : Fin s, (u i + (0 : K) ^ (p ^ digitExponents p d i))
          = ∏ i : Fin s, ((-1 : K) * ((σ i : K) ^ (p ^ digitExponents p d i))) :=
            Finset.prod_congr rfl fun i _ => h1 i
        _ = (∏ _i : Fin s, (-1 : K)) * ∏ i : Fin s, ((σ i : K) ^ (p ^ digitExponents p d i)) :=
            Finset.prod_mul_distrib
        _ = (-1 : K) ^ s * ∏ i : Fin s, ((σ i : K) ^ (p ^ digitExponents p d i)) := by
            simp
    rw [h0term, ← mul_assoc] at hid
    exact hid
  -- For any two digit positions m₁, m₂ ∈ digitPositions p d and any β ∈ A'', β^(p^(m₂ - m₁)) = β
  have hpair : ∀ β ∈ A'', ∀ m₁ ∈ digitPositions p d, ∀ m₂ ∈ digitPositions p d,
      β ^ (p ^ (m₂ - m₁)) = β := by
    intro β hβ m₁ hm₁ m₂ hm₂
    by_cases hlt : m₁ < m₂
    · by_cases hβ0 : β = 0
      · rw [hβ0, zero_pow (Nat.pow_pos hp.out.pos).ne']
      · by_cases hβ1 : β = 1
        · rw [hβ1, one_pow]
        · have hβB : β ∈ B'' := Finset.mem_erase.2 ⟨hβ0, hβ⟩
          -- Pick i, j : Fin s with digitExponents p d i = m₁ and digitExponents p d j = m₂
          have hi_ex : ∃ i : Fin s, digitExponents p d i = m₁ := by
            have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin s => digitExponents p d i = m₁)).card := by
              rw [card_filter_digitExponents_eq]
              exact Nat.pos_of_ne_zero (Finset.mem_filter.1 hm₁).2
            obtain ⟨i, hi⟩ := Finset.card_pos.1 hcard_pos
            exact ⟨i, (Finset.mem_filter.1 hi).2⟩
          have hj_ex : ∃ j : Fin s, digitExponents p d j = m₂ := by
            have hcard_pos : 0 < (Finset.univ.filter (fun j : Fin s => digitExponents p d j = m₂)).card := by
              rw [card_filter_digitExponents_eq]
              exact Nat.pos_of_ne_zero (Finset.mem_filter.1 hm₂).2
            obtain ⟨j, hj⟩ := Finset.card_pos.1 hcard_pos
            exact ⟨j, (Finset.mem_filter.1 hj).2⟩
          obtain ⟨i, hi⟩ := hi_ex
          obtain ⟨j, hj⟩ := hj_ex
          have hij : i ≠ j := fun heq => by rw [heq] at hi; omega
          -- Build a bijection σ : Fin s ≃ B'' with σ i = 1 and σ j = β
          let σ₀ : Fin s ≃ B'' :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardB''])).symm
          let e₁ : B'' := ⟨1, h1B''⟩
          let e₂ : B'' := ⟨β, hβB⟩
          have he₁₂ : e₁ ≠ e₂ := fun h => hβ1 (congr_arg Subtype.val h).symm
          let σ₁ : Fin s ≃ B'' := σ₀.trans (Equiv.swap (σ₀ i) e₁)
          have hσ₁i : σ₁ i = e₁ := by simp [σ₁]
          have hσ₁j_ne : σ₁ j ≠ e₁ := by
            intro h
            exact hij (σ₁.injective (hσ₁i.trans h.symm))
          let σ : Fin s ≃ B'' := σ₁.trans (Equiv.swap (σ₁ j) e₂)
          have hσi : σ i = e₁ := by
            change Equiv.swap (σ₁ j) e₂ (σ₁ i) = e₁
            rw [hσ₁i, Equiv.swap_apply_of_ne_of_ne hσ₁j_ne.symm he₁₂]
          have hσj : σ j = e₂ := by
            change Equiv.swap (σ₁ j) e₂ (σ₁ j) = e₂
            simp
          let σ' : Fin s ≃ B'' := (Equiv.swap i j).trans σ
          have h1 := hprod_inv σ
          have h2 := hprod_inv σ'
          have hc0_ne : c'' 0 * (-1 : K) ^ s ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at h1
            exact zero_ne_one h1
          have hprodeq :
              ∏ k : Fin s, ((σ k : K) ^ (p ^ digitExponents p d k)) =
                ∏ k : Fin s, ((σ' k : K) ^ (p ^ digitExponents p d k)) :=
            mul_left_cancel₀ hc0_ne (h1.trans h2.symm)
          -- Factor out k = i and k = j from both products
          let Srest : Finset (Fin s) := (Finset.univ.erase i).erase j
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
          have hsplit : ∀ τ : Fin s ≃ B'',
              ∏ k : Fin s, ((τ k : K) ^ (p ^ digitExponents p d k)) =
                ((τ i : K) ^ (p ^ digitExponents p d i)) *
                ((τ j : K) ^ (p ^ digitExponents p d j)) *
                ∏ k ∈ Srest, ((τ k : K) ^ (p ^ digitExponents p d k)) := by
            intro τ
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ hj_mem, mul_assoc]
          rw [hsplit σ, hsplit σ'] at hprodeq
          have hrest_eq :
              ∏ k ∈ Srest, ((σ' k : K) ^ (p ^ digitExponents p d k)) =
                ∏ k ∈ Srest, ((σ k : K) ^ (p ^ digitExponents p d k)) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [σ', Equiv.swap_apply_of_ne_of_ne hki hkj]
          rw [hrest_eq] at hprodeq
          have hrest_ne : ∏ k ∈ Srest, ((σ k : K) ^ (p ^ digitExponents p d k)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
            exact pow_ne_zero _ (Finset.ne_of_mem_erase (σ k).2)
          have hcancel := mul_right_cancel₀ hrest_ne hprodeq
          have hσ'i : (σ' i : K) = β := by
            change (σ (Equiv.swap i j i) : K) = β
            simp [hσj, e₂]
          have hσ'j : (σ' j : K) = 1 := by
            change (σ (Equiv.swap i j j) : K) = 1
            simp [hσi, e₁]
          have hσi' : (σ i : K) = 1 := by simp [hσi, e₁]
          have hσj' : (σ j : K) = β := by simp [hσj, e₂]
          rw [hσi', hσj', hσ'i, hσ'j, hi, hj] at hcancel
          simp only [one_pow, one_mul, mul_one] at hcancel
          -- hcancel : β ^ (p ^ m₂) = β ^ (p ^ m₁)
          apply frobenius_pow_injective (p := p) m₁
          dsimp only
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le, hcancel]
    · have hsub0 : m₂ - m₁ = 0 := by omega
      simp [hsub0]
  intro a ha
  have hmem : (a - τ) / lam ∈ A'' := Finset.mem_image_of_mem _ ha
  unfold digitSpacingGCD
  apply pow_prime_pow_finset_gcd_eq_self
  intro ij hij
  rw [Finset.mem_product] at hij
  exact hpair ((a - τ) / lam) hmem ij.1 hij.1 ij.2 hij.2

/-- Euler–Lagrange divided-difference identity over any field `K`:
for any `Y : Finset K` of cardinality `s + 1`, the divided-difference weights
`w y = (∏ z ∈ Y.erase y, (y - z))⁻¹` satisfy `∑ y ∈ Y, w y * y ^ j = 0` for `j < s`
and `∑ y ∈ Y, w y * y ^ s = 1`. -/
private lemma euler_lagrange_divided_diff {K : Type*} [Field K] [DecidableEq K]
    (Y : Finset K) (s : ℕ) (hY : Y.card = s + 1) :
    (∀ j < s, ∑ y ∈ Y, (∏ z ∈ Y.erase y, (y - z))⁻¹ * y ^ j = 0) ∧
    ∑ y ∈ Y, (∏ z ∈ Y.erase y, (y - z))⁻¹ * y ^ s = 1 := by
  have haux : ∀ j ≤ s,
      ∑ y ∈ Y, (∏ z ∈ Y.erase y, (y - z))⁻¹ * y ^ j = if j = s then 1 else 0 := by
    intro j hj
    let L : K → Polynomial K := fun y => ∏ z ∈ Y.erase y, (Polynomial.X - Polynomial.C z)
    let w : K → K := fun y => (∏ z ∈ Y.erase y, (y - z))⁻¹
    let P : Polynomial K := Polynomial.X ^ j - ∑ y ∈ Y, Polynomial.C (w y * y ^ j) * L y
    have hL_monic : ∀ y ∈ Y, (L y).Monic := fun y _ =>
      Polynomial.monic_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z
    have hL_deg : ∀ y ∈ Y, (L y).natDegree = s := by
      intro y hy
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)]
      have h1 : ∑ z ∈ Y.erase y, (Polynomial.X - Polynomial.C z).natDegree =
          ∑ _z ∈ Y.erase y, 1 := Finset.sum_congr rfl fun z _ => Polynomial.natDegree_X_sub_C z
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hy, hY]
      omega
    have hP_deg : P.natDegree ≤ s := by
      apply le_trans (Polynomial.natDegree_sub_le _ _)
      refine max_le (by rw [Polynomial.natDegree_X_pow]; exact hj) ?_
      apply le_trans (Polynomial.natDegree_sum_le _ _)
      refine Finset.sup_le fun y hy => ?_
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [hL_deg y hy])
    have hP_eval : ∀ y₀ ∈ Y, P.eval y₀ = 0 := by
      intro y₀ hy₀
      have heval_sum : (∑ y ∈ Y, Polynomial.C (w y * y ^ j) * L y).eval y₀ =
          ∑ y ∈ Y, (w y * y ^ j) * (L y).eval y₀ := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun y _ => by simp
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
      rw [Finset.sum_eq_single y₀]
      · have hLy0 : (L y₀).eval y₀ = ∏ z ∈ Y.erase y₀, (y₀ - z) := by
          simp [L, Polynomial.eval_prod]
        have hne0 : ∏ z ∈ Y.erase y₀, (y₀ - z) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.2 fun z hz => ?_
          exact sub_ne_zero.2 (Finset.ne_of_mem_erase hz).symm
        rw [hLy0]
        dsimp [w]
        rw [mul_assoc, mul_comm (y₀ ^ j), ← mul_assoc, inv_mul_cancel₀ hne0, one_mul, sub_self]
      · intro y hy hyne
        have hLy0 : (L y).eval y₀ = 0 := by
          simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hyne.symm, hy₀⟩) (sub_self y₀)
        rw [hLy0, mul_zero]
      · intro hnot; exact absurd hy₀ hnot
    have hP_zero : P = 0 := by
      by_contra hPne
      have hsub : Y ⊆ P.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact hP_eval y hy
      have hcard_le : Y.card ≤ P.natDegree := by
        calc Y.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
          _ ≤ P.natDegree := Polynomial.card_roots' P
      omega
    have hcoeff := congr_arg (fun q : Polynomial K => q.coeff s) hP_zero
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    have hLs : ∀ y ∈ Y, (L y).coeff s = 1 := by
      intro y hy
      rw [← hL_deg y hy]
      exact (hL_monic y hy).leadingCoeff
    have hsum_eq : ∑ y ∈ Y, w y * y ^ j * (L y).coeff s = ∑ y ∈ Y, w y * y ^ j :=
      Finset.sum_congr rfl fun y hy => by rw [hLs y hy, mul_one]
    rw [hsum_eq] at hcoeff
    have heq := sub_eq_zero.1 hcoeff
    rw [← heq]
    by_cases hjs : j = s
    · simp [hjs]
    · simp [hjs, Ne.symm hjs]
  exact ⟨fun j hj => by simpa [ne_of_lt hj] using haux j hj.le, by simpa using haux s le_rfl⟩

/-- **Part 2 (Main Theorem C, Finset form) — Exact Sharp-Minimum Dichotomy**:
Over ANY field `K` of prime characteristic `p` (finite or infinite), if `d` has at least two
nonzero base-`p` digit positions, then a shift-annihilator of minimum size `digitSum p d + 1`
exists over `K` if and only if `K` contains `digitSum p d` distinct nonzero roots of
`X ^ (p ^ digitSpacingGCD p d - 1) - 1`. -/
theorem exists_minimal_shiftAnnihilator_iff_exists_finset
    {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {d : ℕ} (hpos : 2 ≤ (digitPositions p d).card) :
    (∃ (A : Finset K) (c : K → K), IsShiftAnnihilator d (1 : K) A c ∧ A.card = digitSum p d + 1) ↔
      ∃ B : Finset K, B.card = digitSum p d ∧
        ∀ b ∈ B, b ≠ 0 ∧ b ^ (p ^ digitSpacingGCD p d - 1) = 1 := by
  classical
  have hg_pos : 0 < digitSpacingGCD p d := digitSpacingGCD_pos_of_two_le hpos
  have hpg_ge : 2 ≤ p ^ digitSpacingGCD p d := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ digitSpacingGCD p d := Nat.pow_le_pow_right hp.out.pos hg_pos
  constructor
  · rintro ⟨A, c, h, hcard⟩
    obtain ⟨τ, hτ, lam, hlam, hall⟩ := minimal_shiftAnnihilator_affine_subfield hpos h hcard
    let A'' := A.image (fun a => (a - τ) / lam)
    have hinj : Function.Injective (fun a : K => (a - τ) / lam) := fun x y hxy => by
      have h1 := congr_arg (· * lam) hxy
      simp only [div_mul_cancel₀ _ hlam] at h1
      exact sub_left_inj.1 h1
    have h0A'' : (0 : K) ∈ A'' := Finset.mem_image.2 ⟨τ, hτ, by simp⟩
    let B := A''.erase 0
    refine ⟨B, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem h0A'', Finset.card_image_of_injective A hinj, hcard]
      omega
    · intro b hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hb)
      refine ⟨hb0, ?_⟩
      have hfix := hall a ha
      have hmul : ((a - τ) / lam) * ((a - τ) / lam) ^ (p ^ digitSpacingGCD p d - 1) =
          ((a - τ) / lam) * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), hfix, mul_one]
      exact mul_left_cancel₀ hb0 hmul
  · rintro ⟨B, hBcard, hB⟩
    have hp2 : 2 ≤ p := hp.out.two_le
    have h0B : (0 : K) ∉ B := fun h0 => (hB 0 h0).1 rfl
    let A : Finset K := insert 0 B
    have hAcard : A.card = digitSum p d + 1 := by
      rw [Finset.card_insert_of_notMem h0B, hBcard]
    have hA_fix : ∀ a ∈ A, a ^ (p ^ digitSpacingGCD p d) = a := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | haB
      · exact zero_pow (Nat.pow_pos hp.out.pos).ne'
      · have h1 := (hB a haB).2
        calc a ^ (p ^ digitSpacingGCD p d)
            = a ^ ((p ^ digitSpacingGCD p d - 1) + 1) := by congr 1; omega
          _ = a ^ (p ^ digitSpacingGCD p d - 1) * a := pow_succ _ _
          _ = 1 * a := by rw [h1]
          _ = a := one_mul a
    have hA_fix_mul : ∀ a ∈ A, ∀ q : ℕ, a ^ (p ^ (q * digitSpacingGCD p d)) = a := by
      intro a ha q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, pow_add, pow_mul, ih, hA_fix a ha]
    have hpos_ne : (digitPositions p d).Nonempty := Finset.card_pos.1 (by omega)
    let m₀ : ℕ := (digitPositions p d).min' hpos_ne
    have hm₀_mem : m₀ ∈ digitPositions p d := Finset.min'_mem _ hpos_ne
    have hA_frob : ∀ a ∈ A, ∀ m ∈ digitPositions p d, a ^ (p ^ m) = a ^ (p ^ m₀) := by
      intro a ha m hm
      have hm_ge : m₀ ≤ m := Finset.min'_le _ m hm
      have hdvd : digitSpacingGCD p d ∣ (m - m₀) := by
        unfold digitSpacingGCD
        exact Finset.gcd_dvd (b := (m₀, m)) (f := fun ij : ℕ × ℕ => ij.2 - ij.1) (Finset.mem_product.2 ⟨hm₀_mem, hm⟩)
      obtain ⟨q, hq⟩ := hdvd
      have hm_eq : m = q * digitSpacingGCD p d + m₀ := by
        rw [mul_comm, ← hq, Nat.sub_add_cancel hm_ge]
      rw [hm_eq, pow_add, pow_mul, hA_fix_mul a ha q]
    have hpow_collapse : ∀ a ∈ A, ∀ k : ℕ, ¬ p ∣ d.choose k →
        a ^ k = (a ^ (p ^ m₀)) ^ (digitSum p k) := by
      intro a ha k hndvd
      have hkle : ∀ m, k / p ^ m % p ≤ d / p ^ m % p :=
        (not_dvd_choose_iff_digits_le d k).1 hndvd
      have hL : (Nat.digits p k).length ≤ (Nat.digits p d).length := by
        have hk_le_d : k ≤ d := by
          by_contra hgt
          push Not at hgt
          rw [Nat.choose_eq_zero_of_lt hgt] at hndvd
          exact hndvd (dvd_zero p)
        exact Nat.le_length_digits_le p k d hk_le_d
      calc a ^ k
          = a ^ (∑ m ∈ Finset.range (Nat.digits p k).length, ((Nat.digits p k).getD m 0) * p ^ m) := by
            nth_rw 1 [eq_sum_digits_pow (b := p) k]
        _ = ∏ m ∈ Finset.range (Nat.digits p k).length, a ^ (((Nat.digits p k).getD m 0) * p ^ m) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = ∏ m ∈ Finset.range (Nat.digits p k).length, (a ^ (p ^ m₀)) ^ ((Nat.digits p k).getD m 0) := by
            refine Finset.prod_congr rfl fun m hm => ?_
            rw [mul_comm, pow_mul]
            by_cases hk0 : (Nat.digits p k).getD m 0 = 0
            · rw [hk0, pow_zero, pow_zero]
            · have hm_pos : m ∈ digitPositions p d := by
                rw [digitPositions, Finset.mem_filter, Finset.mem_range]
                refine ⟨lt_of_lt_of_le (Finset.mem_range.1 hm) hL, ?_⟩
                rw [digits_getD_eq_div_mod hp2]
                have h1 := hkle m
                rw [digits_getD_eq_div_mod hp2] at hk0
                omega
              rw [hA_frob a ha m hm_pos]
        _ = (a ^ (p ^ m₀)) ^ (∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = (a ^ (p ^ m₀)) ^ (digitSum p k) := by
            rw [digitSum_eq_sum_range]
    -- Apply Euler–Lagrange divided-difference weights on Y = A.image (· ^ (p ^ m₀))
    let f : K → K := fun a => a ^ (p ^ m₀)
    have hf_inj : Function.Injective f := frobenius_pow_injective m₀
    let Y : Finset K := A.image f
    have hYcard : Y.card = digitSum p d + 1 := by
      rw [Finset.card_image_of_injective A hf_inj, hAcard]
    obtain ⟨hEL_low, hEL_top⟩ := euler_lagrange_divided_diff Y (digitSum p d) hYcard
    let c : K → K := fun a => (∏ z ∈ Y.erase (f a), (f a - z))⁻¹
    have hsum_img : ∀ j : ℕ, ∑ a ∈ A, c a * (f a) ^ j =
        ∑ y ∈ Y, (∏ z ∈ Y.erase y, (y - z))⁻¹ * y ^ j := fun j =>
      (Finset.sum_image (f := fun y => (∏ z ∈ Y.erase y, (y - z))⁻¹ * y ^ j)
        (fun x _ y _ hxy => hf_inj hxy)).symm
    refine ⟨A, c, ⟨?_, ?_⟩, hAcard⟩
    · intro k hk_lt
      by_cases hdvd : p ∣ d.choose k
      · have h0 : (d.choose k : K) = 0 := (CharP.cast_eq_zero_iff K p _).2 hdvd
        rw [h0, zero_mul]
      · have hdig_lt : digitSum p k < digitSum p d := by
          have hkle : ∀ m, k / p ^ m % p ≤ d / p ^ m % p :=
            (not_dvd_choose_iff_digits_le d k).1 hdvd
          have hL : (Nat.digits p k).length ≤ (Nat.digits p d).length :=
            Nat.le_length_digits_le p k d hk_lt.le
          have hsum_k : digitSum p k = ∑ m ∈ Finset.range (Nat.digits p d).length, k / p ^ m % p := by
            rw [digitSum_eq_sum_range]
            calc ∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0
                = ∑ m ∈ Finset.range (Nat.digits p k).length, k / p ^ m % p :=
                  Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 k m
              _ = ∑ m ∈ Finset.range (Nat.digits p d).length, k / p ^ m % p := by
                  refine Finset.sum_subset (Finset.range_mono hL) fun m _ hnot => ?_
                  rw [Finset.mem_range] at hnot; push Not at hnot
                  rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod]
          have hsum_d : digitSum p d = ∑ m ∈ Finset.range (Nat.digits p d).length, d / p ^ m % p := by
            rw [digitSum_eq_sum_range]
            exact Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 d m
          rw [hsum_k, hsum_d]
          have hex : ∃ m ∈ Finset.range (Nat.digits p d).length, k / p ^ m % p < d / p ^ m % p := by
            by_contra hall
            push Not at hall
            have heq_all : ∀ m < (Nat.digits p d).length, k / p ^ m % p = d / p ^ m % p :=
              fun m hm => le_antisymm (hkle m) (hall m (Finset.mem_range.2 hm))
            have hkeq : k = d := by
              have h1 : k = ∑ m ∈ Finset.range (Nat.digits p d).length, (k / p ^ m % p) * p ^ m := by
                calc k = ∑ m ∈ Finset.range (Nat.digits p k).length, ((Nat.digits p k).getD m 0) * p ^ m :=
                      eq_sum_digits_pow (b := p) k
                  _ = ∑ m ∈ Finset.range (Nat.digits p k).length, (k / p ^ m % p) * p ^ m :=
                      Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
                  _ = ∑ m ∈ Finset.range (Nat.digits p d).length, (k / p ^ m % p) * p ^ m := by
                      refine Finset.sum_subset (Finset.range_mono hL) fun m _ hnot => ?_
                      rw [Finset.mem_range] at hnot; push Not at hnot
                      rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod, zero_mul]
              rw [h1]
              conv_rhs => rw [eq_sum_digits_pow (b := p) d]
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [digits_getD_eq_div_mod hp2, heq_all m (Finset.mem_range.1 hm)]
            omega
          exact Finset.sum_lt_sum (fun m _ => hkle m) hex
        have hsum_eq : ∑ a ∈ A, c a * a ^ k = ∑ a ∈ A, c a * (f a) ^ (digitSum p k) :=
          Finset.sum_congr rfl fun a ha => by rw [hpow_collapse a ha k hdvd]
        rw [hsum_eq, hsum_img, hEL_low _ hdig_lt, mul_zero]
    · have hndvd_self : ¬ p ∣ d.choose d := by rw [Nat.choose_self]; exact hp.out.not_dvd_one
      have hsum_eq : ∑ a ∈ A, c a * a ^ d = ∑ a ∈ A, c a * (f a) ^ (digitSum p d) :=
        Finset.sum_congr rfl fun a ha => by rw [hpow_collapse a ha d hndvd_self]
      rw [hsum_eq, hsum_img, hEL_top]

/-- **Part 2 (Main Theorem C, Polynomial-Roots form) — Exact Sharp-Minimum Dichotomy**:
Over ANY field `K` of prime characteristic `p` (finite, infinite, or imperfect), if `d` has at least two
nonzero base-`p` digit positions, then a shift-annihilator of minimum size `digitSum p d + 1`
exists over `K` if and only if
`digitSum p d ≤ (Polynomial.X ^ (p ^ digitSpacingGCD p d - 1) - 1 : Polynomial K).roots.toFinset.card`.
This resolves the sharp-minimum half (`t_min(d; K) = s_p(d) + 1`) of Donahue's Open Problem `O3`. -/
theorem exists_minimal_shiftAnnihilator_iff
    {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {d : ℕ} (hpos : 2 ≤ (digitPositions p d).card) :
    (∃ (A : Finset K) (c : K → K), IsShiftAnnihilator d (1 : K) A c ∧ A.card = digitSum p d + 1) ↔
      digitSum p d ≤
        (Polynomial.X ^ (p ^ digitSpacingGCD p d - 1) - 1 : Polynomial K).roots.toFinset.card := by
  rw [exists_minimal_shiftAnnihilator_iff_exists_finset hpos]
  let n := p ^ digitSpacingGCD p d - 1
  have hg_pos : 0 < digitSpacingGCD p d := digitSpacingGCD_pos_of_two_le hpos
  have hn_pos : 0 < n := by
    have hpg : 2 ≤ p ^ digitSpacingGCD p d := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ digitSpacingGCD p d := Nat.pow_le_pow_right hp.out.pos hg_pos
    omega
  let R : Finset K := (Polynomial.X ^ n - 1 : Polynomial K).roots.toFinset
  have hpoly_ne : (Polynomial.X ^ n - 1 : Polynomial K) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : Polynomial K => q.coeff 0) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_zero, Ne.symm (ne_of_gt hn_pos), ↓reduceIte, zero_sub, neg_eq_zero] at hc
    exact one_ne_zero hc
  have hmemR : ∀ b : K, b ∈ R ↔ b ≠ 0 ∧ b ^ n = 1 := by
    intro b
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    constructor
    · intro hb
      refine ⟨?_, hb⟩
      intro hb0
      rw [hb0, zero_pow hn_pos.ne'] at hb
      exact zero_ne_one hb
    · exact fun h => h.2
  constructor
  · rintro ⟨B, hBcard, hB⟩
    have hsub : B ⊆ R := fun b hb => (hmemR b).2 (hB b hb)
    rw [← hBcard]
    exact Finset.card_le_card hsub
  · intro hle
    obtain ⟨B, hBR, hBcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨B, hBcard, fun b hb => (hmemR b).1 (hBR hb)⟩

/-! ## Section 4: Part 3 — Exact Non-Subgroup 5-Point Collapse at `d = 13` in Characteristic `3`, over `𝔽_27`, and over Algebraically Closed Fields -/

/-- The irreducible cubic polynomial `X ^ 3 - X - 2` over `ZMod 3` defining `𝔽_27`. -/
noncomputable def f27Poly : Polynomial (ZMod 3) :=
  Polynomial.X ^ 3 - Polynomial.X - Polynomial.C 2

lemma f27Poly_natDegree : f27Poly.natDegree = 3 := by
  unfold f27Poly
  compute_degree!

lemma irreducible_f27Poly : Irreducible f27Poly := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [f27Poly_natDegree]; decide) (by rw [f27Poly_natDegree])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hne : f27Poly ≠ 0 := by
    intro h0
    have := f27Poly_natDegree
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot] at hx
  have hev : f27Poly.eval x = x ^ 3 - x - 2 := by
    simp [f27Poly]
  rw [hev] at hx
  fin_cases x <;> exact absurd hx (by decide)

instance : Fact (Irreducible f27Poly) := ⟨irreducible_f27Poly⟩

/-- Explicit finite field `𝔽_27 = 𝔽_3[t]/(t^3 - t - 2)`. -/
abbrev F27 : Type := AdjoinRoot f27Poly

/-- The generator `t` of `F27`, satisfying `t ^ 3 = t + 2`. -/
noncomputable def f27Gen : F27 := AdjoinRoot.root f27Poly

lemma f27Gen_cube : f27Gen ^ 3 = f27Gen + 2 := by
  have hroot : Polynomial.eval₂ (AdjoinRoot.of f27Poly) f27Gen f27Poly = 0 :=
    AdjoinRoot.eval₂_root f27Poly
  change Polynomial.eval₂ (AdjoinRoot.of f27Poly) f27Gen
    (Polynomial.X ^ 3 - Polynomial.X - Polynomial.C 2) = 0 at hroot
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hroot
  have h2 : AdjoinRoot.of f27Poly (2 : ZMod 3) = (2 : F27) := by
    change AdjoinRoot.of f27Poly ((2 : ℕ) : ZMod 3) = ((2 : ℕ) : F27)
    rw [map_natCast]
  rw [h2] at hroot
  exact sub_eq_zero.1 (by linear_combination hroot)

instance instCharPF27 : CharP F27 3 := by
  have h3 : (3 : F27) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    have hmap := congr_arg (AdjoinRoot.of f27Poly) this
    simpa [map_ofNat] using hmap
  have hdvd : ringChar F27 ∣ 3 := (ringChar.spec F27 3).1 h3
  have hp3 : Nat.Prime 3 := by decide
  rcases hp3.eq_one_or_self_of_dvd (ringChar F27) hdvd with h1 | h3'
  · exfalso
    have := ringChar.Nat.cast_ringChar (R := F27)
    rw [h1, Nat.cast_one] at this
    exact one_ne_zero this
  · convert ringChar.charP F27
    exact h3'.symm

/-- Explicit `Fintype` instance on `F27` of cardinality `27`. -/
noncomputable instance instFintypeF27 : Fintype F27 := by
  have hne : f27Poly ≠ 0 := irreducible_f27Poly.ne_zero
  let b := AdjoinRoot.powerBasisAux hne
  exact Fintype.ofEquiv (Fin f27Poly.natDegree → ZMod 3) b.equivFun.toEquiv.symm

lemma card_F27 : Fintype.card F27 = 27 := by
  have hne : f27Poly ≠ 0 := irreducible_f27Poly.ne_zero
  let b := AdjoinRoot.powerBasisAux hne
  have heq : Fintype.card F27 = Fintype.card (Fin f27Poly.natDegree → ZMod 3) :=
    Fintype.card_congr b.equivFun.toEquiv
  rw [heq, Fintype.card_fun, Fintype.card_fin, ZMod.card, f27Poly_natDegree]
  norm_num

private lemma digitSum_three_13 : digitSum 3 13 = 3 := by
  unfold digitSum
  decide

private lemma digitPositions_three_13 : digitPositions 3 13 = {0, 1, 2} := by
  unfold digitPositions
  decide

private lemma digitSpacingGCD_three_13 : digitSpacingGCD 3 13 = 1 := by
  unfold digitSpacingGCD
  rw [digitPositions_three_13]
  decide

/-- **Part 3 (Lower Bound) — Impossibility at size `≤ 4` for `d = 13` in ANY characteristic-3 field**:
Over ANY field `K` of characteristic `3` (finite or algebraically closed), no monic
shift-annihilator of degree `13` can have `A.card ≤ 4` (since `s_3(13) = 3`, `g_3(13) = 1`,
and `3 > 3 ^ 1 - 1 = 2`). -/
theorem not_exists_shiftAnnihilator_d13_card_le_four
    {K : Type*} [Field K] [CharP K 3] :
    ¬ ∃ (A : Finset K) (c : K → K), IsShiftAnnihilator 13 (1 : K) A c ∧ A.card ≤ 4 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rintro ⟨A, c, h, hle⟩
  have hge := digitSum_add_one_le_card_of_isShiftAnnihilator (p := 3) h
  rw [digitSum_three_13] at hge
  have hcard : A.card = digitSum 3 13 + 1 := by rw [digitSum_three_13]; omega
  have hpos : 2 ≤ (digitPositions 3 13).card := by
    rw [digitPositions_three_13]; decide
  have hroots := (exists_minimal_shiftAnnihilator_iff (p := 3) hpos).1 ⟨A, c, h, hcard⟩
  rw [digitSum_three_13, digitSpacingGCD_three_13] at hroots
  have hdeg : (Polynomial.X ^ (3 ^ 1 - 1) - 1 : Polynomial K).natDegree ≤ 2 := by
    apply le_trans (Polynomial.natDegree_sub_le _ _)
    simp
  have hcard_le : (Polynomial.X ^ (3 ^ 1 - 1) - 1 : Polynomial K).roots.toFinset.card ≤ 2 := by
    calc (Polynomial.X ^ (3 ^ 1 - 1) - 1 : Polynomial K).roots.toFinset.card
        ≤ (Polynomial.X ^ (3 ^ 1 - 1) - 1 : Polynomial K).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ (3 ^ 1 - 1) - 1 : Polynomial K).natDegree := Polynomial.card_roots' _
      _ ≤ 2 := hdeg
  omega

/-- **Part 3 (Explicit 5-Point Non-Subgroup Collapse Witness)**:
Over ANY field `K` of characteristic `3` containing an element `t` with `t ^ 3 = t + 2`
(in particular `𝔽_27` and `𝔽̄_3`), the 5 shifts `{0, 1, t, 2 + 2*t + t^2, 2 + 2*t^2}` with
weights `(1, -1, 1, 1, 1)` form a monic shift-annihilator of degree `13` with `A.card = 5`. -/
theorem exists_shiftAnnihilator_d13_card_five
    {K : Type*} [Field K] [CharP K 3] [DecidableEq K]
    {t : K} (ht : t ^ 3 = t + 2) :
    ∃ (A : Finset K) (c : K → K), IsShiftAnnihilator 13 (1 : K) A c ∧ A.card = 5 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have ht0 : t ^ 3 - t - 2 = 0 := by linear_combination ht
  let a0 : K := 0
  let a1 : K := 1
  let a2 : K := t
  let a3 : K := 2 + 2 * t + t ^ 2
  let a4 : K := 2 + 2 * t ^ 2
  -- Pairwise distinctness of {a0, a1, a2, a3, a4} via explicit inverses in F_3[t]/(t^3 - t - 2)
  have ne_of_mul_eq_one : ∀ x y u : K, (x - y) * u = 1 → x ≠ y := by
    intro x y u hmul heq
    rw [heq, sub_self, zero_mul] at hmul
    exact zero_ne_one hmul
  have h10 : a1 ≠ a0 := ne_of_mul_eq_one a1 a0 1 (by dsimp [a0, a1]; ring)
  have h20 : a2 ≠ a0 := ne_of_mul_eq_one a2 a0 (1 + 2 * t ^ 2)
    (by dsimp [a0, a2]; linear_combination 2 * ht0 + (t + 1) * h3)
  have h30 : a3 ≠ a0 := ne_of_mul_eq_one a3 a0 (2 + 2 * t + 2 * t ^ 2)
    (by dsimp [a0, a3]; linear_combination (2 * t + 6) * ht0 + (4 * t ^ 2 + 6 * t + 5) * h3)
  have h40 : a4 ≠ a0 := ne_of_mul_eq_one a4 a0 (1 + 2 * t + t ^ 2)
    (by dsimp [a0, a4]; linear_combination (2 * t + 4) * ht0 + (2 * t ^ 2 + 4 * t + 3) * h3)
  have h21 : a2 ≠ a1 := ne_of_mul_eq_one a2 a1 (2 * t + 2 * t ^ 2)
    (by dsimp [a1, a2]; linear_combination 2 * ht0 + h3)
  have h31 : a3 ≠ a1 := ne_of_mul_eq_one a3 a1 (2 + 2 * t ^ 2)
    (by dsimp [a1, a3]; linear_combination (2 * t + 4) * ht0 + (2 * t ^ 2 + 4 * t + 3) * h3)
  have h41 : a4 ≠ a1 := ne_of_mul_eq_one a4 a1 t
    (by dsimp [a1, a4]; linear_combination 2 * ht0 + (t + 1) * h3)
  have h32 : a3 ≠ a2 := ne_of_mul_eq_one a3 a2 (2 * t ^ 2)
    (by dsimp [a2, a3]; linear_combination (2 * t + 2) * ht0 + (2 * t ^ 2 + 2 * t + 1) * h3)
  have h42 : a4 ≠ a2 := ne_of_mul_eq_one a4 a2 (2 + 2 * t + t ^ 2)
    (by dsimp [a2, a4]; linear_combination (2 * t + 3) * ht0 + (2 * t ^ 2 + 3 * t + 3) * h3)
  have h43 : a4 ≠ a3 := ne_of_mul_eq_one a4 a3 (1 + 2 * t)
    (by dsimp [a3, a4]; linear_combination 2 * ht0 + (1 - t ^ 2) * h3)
  let A : Finset K := {a0, a1, a2, a3, a4}
  let c : K → K := fun x => if x = a1 then -1 else 1
  have hcard : A.card = 5 := by
    simp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h43.symm]
    · simp [h32.symm, h42.symm]
    · simp [h21.symm, h31.symm, h41.symm]
    · simp [h10.symm, h20.symm, h30.symm, h40.symm]
  have hsum : ∀ k : ℕ, ∑ a ∈ A, c a * a ^ k =
      a0 ^ k - a1 ^ k + a2 ^ k + a3 ^ k + a4 ^ k := by
    intro k
    simp only [A]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · simp only [c, h10.symm, h21, h31, h41, ↓reduceIte]
      ring
    · simp [h43.symm]
    · simp [h32.symm, h42.symm]
    · simp [h21.symm, h31.symm, h41.symm]
    · simp [h10.symm, h20.symm, h30.symm, h40.symm]
  -- Precompute cubes and 9th powers in characteristic 3
  have ha2_3 : a2 ^ 3 = t + 2 := ht
  have ha2_9 : a2 ^ 9 = t + 1 := by
    calc a2 ^ 9 = (a2 ^ 3) ^ 3 := by ring
      _ = (t + 2) ^ 3 := by rw [ha2_3]
      _ = t + 1 := by linear_combination ht0 + (2 * t ^ 2 + 4 * t + 3) * h3
  have ha3_3 : a3 ^ 3 = t ^ 2 + 1 := by
    dsimp [a3]
    linear_combination (t ^ 3 + 6 * t ^ 2 + 19 * t + 40) * ht0 + (22 * t ^ 2 + 34 * t + 29) * h3
  have ha3_9 : a3 ^ 9 = t ^ 2 + t + 2 := by
    calc a3 ^ 9 = (a3 ^ 3) ^ 3 := by ring
      _ = (t ^ 2 + 1) ^ 3 := by rw [ha3_3]
      _ = t ^ 2 + t + 2 := by
          linear_combination (t ^ 3 + 4 * t + 2) * ht0 + (2 * t ^ 2 + 3 * t + 1) * h3
  have ha4_3 : a4 ^ 3 = 2 * t ^ 2 + 2 * t + 1 := by
    dsimp [a4]
    linear_combination (8 * t ^ 3 + 32 * t + 16) * ht0 + (18 * t ^ 2 + 26 * t + 13) * h3
  have ha4_9 : a4 ^ 9 = 2 * t ^ 2 + t + 1 := by
    calc a4 ^ 9 = (a4 ^ 3) ^ 3 := by ring
      _ = (2 * t ^ 2 + 2 * t + 1) ^ 3 := by rw [ha4_3]
      _ = 2 * t ^ 2 + t + 1 := by
          linear_combination (8 * t ^ 3 + 24 * t ^ 2 + 44 * t + 72) * ht0 +
            (36 * t ^ 2 + 55 * t + 48) * h3
  have hzero_cast : ∀ n : ℕ, 3 ∣ n → (n : K) = 0 := fun n hn =>
    (CharP.cast_eq_zero_iff K 3 n).2 hn
  refine ⟨A, c, ⟨?_, ?_⟩, hcard⟩
  · intro k hk
    interval_cases k
    · suffices ∑ a ∈ A, c a * a ^ 0 = 0 by rw [this, mul_zero]
      rw [hsum 0]; simp only [pow_zero]; linear_combination h3
    · suffices ∑ a ∈ A, c a * a ^ 1 = 0 by rw [this, mul_zero]
      rw [hsum 1]; simp only [pow_one]; dsimp [a0, a1, a2, a3, a4]
      linear_combination (t ^ 2 + t + 1) * h3
    · rw [hzero_cast (Nat.choose 13 2) (by decide), zero_mul]
    · suffices ∑ a ∈ A, c a * a ^ 3 = 0 by rw [this, mul_zero]
      rw [hsum 3, ha2_3, ha3_3, ha4_3]; dsimp [a0, a1]
      linear_combination (t ^ 2 + t + 1) * h3
    · suffices ∑ a ∈ A, c a * a ^ 4 = 0 by rw [this, mul_zero]
      rw [hsum 4]
      have h4 : ∀ x : K, x ^ 4 = x * x ^ 3 := fun x => by ring
      rw [h4 a2, h4 a3, h4 a4, ha2_3, ha3_3, ha4_3]; dsimp [a0, a1, a2, a3, a4]
      linear_combination (5 * t + 6) * ht0 + (5 * t ^ 2 + 8 * t + 5) * h3
    · rw [hzero_cast (Nat.choose 13 5) (by decide), zero_mul]
    · rw [hzero_cast (Nat.choose 13 6) (by decide), zero_mul]
    · rw [hzero_cast (Nat.choose 13 7) (by decide), zero_mul]
    · rw [hzero_cast (Nat.choose 13 8) (by decide), zero_mul]
    · suffices ∑ a ∈ A, c a * a ^ 9 = 0 by rw [this, mul_zero]
      rw [hsum 9, ha2_9, ha3_9, ha4_9]; dsimp [a0, a1]
      linear_combination (t ^ 2 + t + 1) * h3
    · suffices ∑ a ∈ A, c a * a ^ 10 = 0 by rw [this, mul_zero]
      rw [hsum 10]
      have h10 : ∀ x : K, x ^ 10 = x * x ^ 9 := fun x => by ring
      rw [h10 a2, h10 a3, h10 a4, ha2_9, ha3_9, ha4_9]; dsimp [a0, a1, a2, a3, a4]
      linear_combination (5 * t + 5) * ht0 + (6 * t ^ 2 + 8 * t + 5) * h3
    · rw [hzero_cast (Nat.choose 13 11) (by decide), zero_mul]
    · suffices ∑ a ∈ A, c a * a ^ 12 = 0 by rw [this, mul_zero]
      rw [hsum 12]
      have h12 : ∀ x : K, x ^ 12 = x ^ 3 * x ^ 9 := fun x => by ring
      rw [h12 a2, h12 a3, h12 a4, ha2_3, ha3_3, ha4_3, ha2_9, ha3_9, ha4_9]; dsimp [a0, a1]
      linear_combination (5 * t + 7) * ht0 + (5 * t ^ 2 + 8 * t + 6) * h3
  · rw [hsum 13]
    have h13 : ∀ x : K, x ^ 13 = x * x ^ 3 * x ^ 9 := fun x => by ring
    rw [h13 a2, h13 a3, h13 a4, ha2_3, ha3_3, ha4_3, ha2_9, ha3_9, ha4_9]
    dsimp [a0, a1, a2, a3, a4]
    linear_combination (9 * t ^ 3 + 15 * t ^ 2 + 36 * t + 61) * ht0 +
      (31 * t ^ 2 + 49 * t + 42) * h3

/-- Corollary: `F27` (cardinality `27`, char `3`) admits a 5-point shift-annihilator at `d = 13`
and none of cardinality `≤ 4`. -/
theorem exists_shiftAnnihilator_d13_F27 :
    (∃ (A : Finset F27) (c : F27 → F27), IsShiftAnnihilator 13 (1 : F27) A c ∧ A.card = 5) ∧
    ¬ ∃ (A : Finset F27) (c : F27 → F27), IsShiftAnnihilator 13 (1 : F27) A c ∧ A.card ≤ 4 :=
  ⟨exists_shiftAnnihilator_d13_card_five f27Gen_cube, not_exists_shiftAnnihilator_d13_card_le_four⟩

/-- **Part 3 (Algebraically Closed Corollary, `R1`) — Exact `t_min(13; 𝔽̄_3) = 5`**:
Over ANY algebraically closed field `K` of characteristic `3`, every monic shift-annihilator
of degree `13` has at least `5` shifts, and a `5`-shift monic annihilator exists (obtained by
picking a root `t ∈ K` of `X ^ 3 - X - 2` via `IsAlgClosed.exists_root`). -/
theorem exists_shiftAnnihilator_d13_algClosed
    {K : Type*} [Field K] [CharP K 3] [IsAlgClosed K] [DecidableEq K] :
    (∀ (A : Finset K) (c : K → K), IsShiftAnnihilator 13 (1 : K) A c → 5 ≤ A.card) ∧
    (∃ (A : Finset K) (c : K → K), A.card = 5 ∧ IsShiftAnnihilator 13 (1 : K) A c) := by
  constructor
  · intro A c h
    by_contra hlt
    exact not_exists_shiftAnnihilator_d13_card_le_four ⟨A, c, h, by omega⟩
  · let P : Polynomial K := Polynomial.X ^ 3 - Polynomial.X - Polynomial.C 2
    have hnat : P.natDegree = 3 := by
      dsimp [P]
      compute_degree!
    have hne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hnat
      omega
    have hdeg : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hne, hnat]
      decide
    obtain ⟨t, ht_root⟩ := IsAlgClosed.exists_root P hdeg
    have ht : t ^ 3 = t + 2 := by
      rw [Polynomial.IsRoot] at ht_root
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at ht_root
      linear_combination ht_root
    obtain ⟨A, c, hA, hcard⟩ := exists_shiftAnnihilator_d13_card_five ht
    exact ⟨A, c, hcard, hA⟩

/-! ## Section 5: Part 4 — Total Destruction over `ZMod (p ^ m)` (`m ≥ 2`) & Exact 3-Tier `ZMod (p ^ 2)` Kummer–Fermat-Quotient Dichotomy -/

/-- Forward finite-difference operator of order `n` on `ℕ → R`. -/
private def fwdDiff {R : Type*} [CommRing R] : ℕ → (ℕ → R) → ℕ → R
  | 0, f, x => f x
  | n + 1, f, x => fwdDiff n f (x + 1) - fwdDiff n f x

private lemma fwdDiff_add {R : Type*} [CommRing R] (n : ℕ) (f g : ℕ → R) (x : ℕ) :
    fwdDiff n (fun y => f y + g y) x = fwdDiff n f x + fwdDiff n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_sub {R : Type*} [CommRing R] (n : ℕ) (f g : ℕ → R) (x : ℕ) :
    fwdDiff n (fun y => f y - g y) x = fwdDiff n f x - fwdDiff n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_const_mul {R : Type*} [CommRing R] (n : ℕ) (a : R) (f : ℕ → R) (x : ℕ) :
    fwdDiff n (fun y => a * f y) x = a * fwdDiff n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_sum {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι) (n : ℕ)
    (f : ι → ℕ → R) (x : ℕ) :
    fwdDiff n (fun y => ∑ j ∈ S, f j y) x = ∑ j ∈ S, fwdDiff n (f j) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hzero : ∀ m y, fwdDiff m (fun _ => (0 : R)) y = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro y; simp [fwdDiff, ih]
    simpa using hzero n x
  | @insert a S ha ih =>
    have hfun : (fun y => ∑ j ∈ insert a S, f j y) =
        fun y => f a y + ∑ j ∈ S, f j y := funext fun y => Finset.sum_insert ha
    rw [hfun, fwdDiff_add, ih, Finset.sum_insert ha]

private lemma fwdDiff_succ_shift {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) (x : ℕ) :
    fwdDiff (n + 1) f x = fwdDiff n (fun y => f (y + 1) - f y) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change fwdDiff (n + 1) f (x + 1) - fwdDiff (n + 1) f x =
      fwdDiff n (fun y => f (y + 1) - f y) (x + 1) - fwdDiff n (fun y => f (y + 1) - f y) x
    rw [ih (x + 1), ih x]

private lemma fwdDiff_pow {R : Type*} [CommRing R] :
    ∀ (n k x : ℕ),
      (k < n → fwdDiff n (fun y => (y : R) ^ k) x = 0) ∧
      fwdDiff n (fun y => (y : R) ^ n) x = (n.factorial : R) := by
  intro n
  induction n with
  | zero =>
    intro k x
    exact ⟨fun hk => absurd hk (Nat.not_lt_zero k), by simp [fwdDiff]⟩
  | succ n ih =>
    intro k x
    have hdiff : ∀ m y : ℕ, ((y + 1 : ℕ) : R) ^ m - (y : R) ^ m =
        ∑ j ∈ Finset.range m, (m.choose j : R) * (y : R) ^ j := by
      intro m y
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    constructor
    · intro hk
      rw [fwdDiff_succ_shift]
      have hfun : (fun y : ℕ => ((y + 1 : ℕ) : R) ^ k - (y : R) ^ k) =
          fun y : ℕ => ∑ j ∈ Finset.range k, (k.choose j : R) * (y : R) ^ j :=
        funext (hdiff k)
      rw [hfun, fwdDiff_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [fwdDiff_const_mul, (ih j x).1 (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.lt_succ_iff.1 hk)),
        mul_zero]
    · rw [fwdDiff_succ_shift]
      have hfun : (fun y : ℕ => ((y + 1 : ℕ) : R) ^ (n + 1) - (y : R) ^ (n + 1)) =
          fun y : ℕ => ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : R) * (y : R) ^ j :=
        funext (hdiff (n + 1))
      rw [hfun, fwdDiff_sum, Finset.sum_range_succ]
      have hlow : ∑ j ∈ Finset.range n,
          fwdDiff n (fun y : ℕ => ((n + 1).choose j : R) * (y : R) ^ j) x = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [fwdDiff_const_mul, (ih j x).1 (Finset.mem_range.1 hj), mul_zero]
      rw [hlow, zero_add, fwdDiff_const_mul, (ih n x).2]
      have hch : (n + 1).choose n = n + 1 := by
        rw [Nat.choose_symm_add]
        simp
      rw [hch, Nat.factorial_succ, Nat.cast_mul]

private lemma fwdDiff_eq_sum {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) (x : ℕ) :
    fwdDiff n f x =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * (n.choose i : R) * f (x + i) := by
  induction n generalizing x with
  | zero => simp [fwdDiff]
  | succ n ih =>
    simp only [fwdDiff, ih (x + 1), ih x]
    have hshift :
        (∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * (n.choose i : R) * f (x + 1 + i)) =
          ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ (n - j) * (n.choose j : R) * f (x + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 2; omega
    rw [hshift]
    -- Expand RHS by splitting i = 0, middle, and i = n + 1
    have h1 :
        ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (n + 1 - i) * ((n + 1).choose i : R) * f (x + i) =
          (-1 : R) ^ (n + 1) * f x +
          ∑ i ∈ Finset.range n,
            (-1 : R) ^ (n - i) * (((n + 1).choose (i + 1) : R)) * f (x + (i + 1)) +
          f (x + (n + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
        Nat.sub_self, pow_zero, Nat.choose_self, one_mul]
      have hmid :
          ∑ k ∈ Finset.range n,
              (-1 : R) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : R) * f (x + (k + 1)) =
            ∑ i ∈ Finset.range n,
              (-1 : R) ^ (n - i) * ((n + 1).choose (i + 1) : R) * f (x + (i + 1)) :=
        Finset.sum_congr rfl fun k _ => by simp [Nat.succ_sub_succ_eq_sub]
      rw [hmid]
      ring
    rw [h1]
    have hA :
        ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ (n - j) * (n.choose j : R) * f (x + (j + 1)) =
          (∑ i ∈ Finset.range n, (-1 : R) ^ (n - i) * (n.choose i : R) * f (x + (i + 1))) +
          f (x + (n + 1)) := by
      rw [Finset.sum_range_succ]
      simp
    have hB :
        ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * (n.choose i : R) * f (x + i) =
          (-1 : R) ^ n * f x +
          ∑ i ∈ Finset.range n, (-1 : R) ^ (n - (i + 1)) * (n.choose (i + 1) : R) * f (x + (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hA, hB]
    have hmid_diff :
        (∑ i ∈ Finset.range n, (-1 : R) ^ (n - i) * (n.choose i : R) * f (x + (i + 1))) -
        (∑ i ∈ Finset.range n, (-1 : R) ^ (n - (i + 1)) * (n.choose (i + 1) : R) * f (x + (i + 1))) =
          ∑ i ∈ Finset.range n, (-1 : R) ^ (n - i) * ((n + 1).choose (i + 1) : R) * f (x + (i + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.1 hi
      have hpow : (-1 : R) ^ (n - i) = -((-1 : R) ^ (n - (i + 1))) := by
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [Nat.choose_succ_succ, Nat.cast_add, hpow]
      ring
    have hpow0 : (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) := by rw [pow_succ]; ring
    rw [hpow0]
    linear_combination hmid_diff

/-- Helper: in `ZMod (p ^ 2)`, if `¬ p ^ 2 ∣ n` and `(n : ZMod (p ^ 2)) * x = 0`,
then the projection of `x` to `ZMod p` is `0`. -/
private lemma zmod_sq_mul_eq_zero_imp_cast_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {n : ℕ} (hndvd : ¬ p ^ 2 ∣ n) {x : ZMod (p ^ 2)}
    (hmul : (n : ZMod (p ^ 2)) * x = 0) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0 := by
  have hp2_pos : 0 < p ^ 2 := Nat.pow_pos hp.out.pos
  have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have hcast : ((n * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hmul
  have hdvd : p ^ 2 ∣ n * x.val := (ZMod.natCast_eq_zero_iff (n * x.val) (p ^ 2)).1 hcast
  have hpx : p ∣ x.val := by
    by_contra hnpx
    have hcop : Nat.Coprime (p ^ 2) x.val :=
      (hp.out.coprime_iff_not_dvd.2 hnpx).pow_left 2
    exact hndvd (hcop.dvd_of_dvd_mul_right hdvd)
  have hzero : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).2 hpx
  have hmap : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = (x.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hmap, hzero]

/-- Helper: in `ZMod (p ^ 2)`, if `¬ p ∣ n` and `(n : ZMod (p ^ 2)) * x = 0`, then `x = 0`. -/
private lemma zmod_sq_eq_zero_of_not_dvd_mul {p : ℕ} [hp : Fact p.Prime]
    {n : ℕ} (hndvd : ¬ p ∣ n) {x : ZMod (p ^ 2)}
    (hmul : (n : ZMod (p ^ 2)) * x = 0) : x = 0 := by
  have hcop : Nat.Coprime n (p ^ 2) := (hp.out.coprime_iff_not_dvd.2 hndvd).symm.pow_right 2
  have hu : IsUnit (n : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime n (p ^ 2)).2 hcop
  exact hu.mul_right_eq_zero.1 hmul

/-- Key Kummer bound for `d ≥ p`: setting `k = d - (p - 1) * p ^ (m₀ - 1)` where
`m₀ = (Nat.digits p d).length - 1 ≥ 1` gives `1 ≤ k < d`, `(p - 1) ∣ (d - k)`,
and `¬ p ^ 2 ∣ d.choose k`. -/
private lemma exists_kummer_le_one_congruent_mod_sub_one
    {p d : ℕ} [hp : Fact p.Prime] (hpd : p ≤ d) :
    ∃ k : ℕ, 1 ≤ k ∧ k < d ∧ (p - 1) ∣ (d - k) ∧ ¬ p ^ 2 ∣ d.choose k := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  let L := (Nat.digits p d).length
  have hL_ge : 2 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hlt_pow : d < p ^ L := Nat.lt_base_pow_length_digits hp.out.one_lt
    have hpow_le : p ^ L ≤ p ^ 1 := Nat.pow_le_pow_right hp_pos (by omega)
    rw [pow_one] at hpow_le
    omega
  let m₀ := L - 1
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_lt : m₀ < L := by omega
  have hd_top_pos : 1 ≤ (Nat.digits p d).getD m₀ 0 := by
    have hne : Nat.digits p d ≠ [] := by
      intro hnil
      have hL0 : L = 0 := by dsimp [L]; simp [hnil]
      omega
    have hlast : (Nat.digits p d).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero p (by omega)
    have hget : (Nat.digits p d).getD m₀ 0 = (Nat.digits p d).getLast hne := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₀_lt]
      rfl
    rw [hget]
    exact Nat.pos_of_ne_zero hlast
  have hd_ge_pow : p ^ m₀ ≤ d := by
    calc p ^ m₀ = 1 * p ^ m₀ := (one_mul _).symm
      _ ≤ ((Nat.digits p d).getD m₀ 0) * p ^ m₀ := Nat.mul_le_mul_right _ hd_top_pos
      _ ≤ ∑ m ∈ Finset.range L, ((Nat.digits p d).getD m 0) * p ^ m :=
          Finset.single_le_sum (f := fun m => ((Nat.digits p d).getD m 0) * p ^ m)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hm₀_lt)
      _ = d := (eq_sum_digits_pow (b := p) d).symm
  let k := d - (p - 1) * p ^ (m₀ - 1)
  have hstep_eq : (p - 1) * p ^ (m₀ - 1) + p ^ (m₀ - 1) = p ^ m₀ := by
    calc (p - 1) * p ^ (m₀ - 1) + p ^ (m₀ - 1)
        = (p - 1 + 1) * p ^ (m₀ - 1) := by ring
      _ = p * p ^ (m₀ - 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = p ^ ((m₀ - 1) + 1) := (pow_succ' p (m₀ - 1)).symm
      _ = p ^ m₀ := by congr 1; omega
  have hk_ge : 1 ≤ k := by
    have h1 : 1 ≤ p ^ (m₀ - 1) := Nat.one_le_pow _ _ hp_pos
    omega
  have hk_lt : k < d := by
    have h1 : 1 ≤ (p - 1) * p ^ (m₀ - 1) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
    omega
  have hd_sub_k : d - k = (p - 1) * p ^ (m₀ - 1) := by omega
  -- Compute digitSum p (d - k) = p - 1
  have hdig_sub : digitSum p (d - k) = p - 1 := by
    rw [hd_sub_k]
    have hpow_dig : ∀ r : ℕ, digitSum p ((p - 1) * p ^ r) = p - 1 := by
      intro r
      induction r with
      | zero =>
        simp only [pow_zero, mul_one, digitSum]
        rw [Nat.digits_of_lt p (p - 1) (by omega) (by omega)]
        simp
      | succ r ih =>
        have heq : (p - 1) * p ^ (r + 1) = p * ((p - 1) * p ^ r) := by rw [pow_succ']; ring
        have hpos_val : 0 < (p - 1) * p ^ (r + 1) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
        unfold digitSum
        rw [Nat.digits_def' hp.out.one_lt hpos_val, heq, Nat.mul_mod_right, Nat.mul_div_right _ hp_pos]
        simpa [digitSum] using ih
    exact hpow_dig (m₀ - 1)
  -- Show digitSum p k ≤ digitSum p d by explicit base-p representation of k
  have hdig_k_le : digitSum p k ≤ digitSum p d := by
    let dig : ℕ → ℕ := fun m => (Nat.digits p d).getD m 0
    have hdig_lt : ∀ m, dig m < p := fun m => digits_getD_lt_base hp2 d m
    by_cases hprev : dig (m₀ - 1) = p - 1
    · let f : ℕ → ℕ := fun m => if m = m₀ - 1 then 0 else dig m
      have hf_lt : ∀ m < L, f m < p := fun m _ => by
        dsimp [f]; split_ifs
        · exact hp_pos
        · exact hdig_lt m
      have hk_eq : k = ∑ m ∈ Finset.range L, f m * p ^ m := by
        have hsum_add : (∑ m ∈ Finset.range L, f m * p ^ m) + (p - 1) * p ^ (m₀ - 1) = d := by
          rw [eq_sum_digits_pow (b := p) d]
          have hm1_mem : m₀ - 1 ∈ Finset.range L := Finset.mem_range.2 (by omega)
          rw [← Finset.add_sum_erase _ _ hm1_mem, ← Finset.add_sum_erase _ _ hm1_mem]
          have hf_at : f (m₀ - 1) = 0 := by simp [f]
          have hrest : ∑ x ∈ (Finset.range L).erase (m₀ - 1), f x * p ^ x =
              ∑ x ∈ (Finset.range L).erase (m₀ - 1), dig x * p ^ x :=
            Finset.sum_congr rfl fun x hx => by
              simp [f, Finset.ne_of_mem_erase hx]
          rw [hf_at, zero_mul, zero_add, hrest]
          change (∑ x ∈ (Finset.range L).erase (m₀ - 1), dig x * p ^ x) + (p - 1) * p ^ (m₀ - 1) =
            dig (m₀ - 1) * p ^ (m₀ - 1) + ∑ x ∈ (Finset.range L).erase (m₀ - 1), dig x * p ^ x
          rw [hprev, add_comm]
        omega
      have hk_dig_sum : digitSum p k = ∑ m ∈ Finset.range L, f m := by
        have hkL : (Nat.digits p k).length ≤ L := Nat.le_length_digits_le p k d hk_lt.le
        rw [digitSum_eq_sum_range]
        calc ∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0
            = ∑ m ∈ Finset.range (Nat.digits p k).length, k / p ^ m % p :=
              Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 k m
          _ = ∑ m ∈ Finset.range L, k / p ^ m % p := by
              refine Finset.sum_subset (Finset.range_mono hkL) fun m _ hnot => ?_
              rw [Finset.mem_range] at hnot; push Not at hnot
              rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod]
          _ = ∑ m ∈ Finset.range L, f m := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [hk_eq, sum_digits_div_pow_mod hp2 f hf_lt m]
              simp [Finset.mem_range.1 hm]
      rw [hk_dig_sum, digitSum_eq_sum_range]
      refine Finset.sum_le_sum fun m _ => ?_
      dsimp [f, dig]; split_ifs <;> omega
    · have hprev_lt : dig (m₀ - 1) < p - 1 := by
        have := hdig_lt (m₀ - 1); omega
      let f : ℕ → ℕ := fun m =>
        if m = m₀ then dig m₀ - 1 else if m = m₀ - 1 then dig (m₀ - 1) + 1 else dig m
      have hf_lt : ∀ m < L, f m < p := fun m _ => by
        dsimp [f]; split_ifs
        · have := hdig_lt m₀; omega
        · omega
        · exact hdig_lt m
      have hk_eq : k = ∑ m ∈ Finset.range L, f m * p ^ m := by
        have hsum_add : (∑ m ∈ Finset.range L, f m * p ^ m) + (p - 1) * p ^ (m₀ - 1) = d := by
          rw [eq_sum_digits_pow (b := p) d]
          have hm0_mem : m₀ ∈ Finset.range L := Finset.mem_range.2 hm₀_lt
          have hm1_mem : m₀ - 1 ∈ (Finset.range L).erase m₀ :=
            Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
          rw [← Finset.add_sum_erase _ _ hm0_mem, ← Finset.add_sum_erase _ _ hm1_mem]
          conv_rhs => rw [← Finset.add_sum_erase _ _ hm0_mem, ← Finset.add_sum_erase _ _ hm1_mem]
          have hrest :
              ∑ x ∈ ((Finset.range L).erase m₀).erase (m₀ - 1), f x * p ^ x =
                ∑ x ∈ ((Finset.range L).erase m₀).erase (m₀ - 1), dig x * p ^ x :=
            Finset.sum_congr rfl fun x hx => by
              have hx1 : x ≠ m₀ - 1 := Finset.ne_of_mem_erase hx
              have hx0 : x ≠ m₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
              simp [f, hx0, hx1]
          rw [hrest]
          have hf0 : f m₀ = dig m₀ - 1 := by simp [f]
          have hf1 : f (m₀ - 1) = dig (m₀ - 1) + 1 := by
            have hne : m₀ - 1 ≠ m₀ := by omega
            simp [f, hne]
          rw [hf0, hf1]
          have htop_eq : (dig m₀ - 1) * p ^ m₀ + p ^ m₀ = dig m₀ * p ^ m₀ := by
            have h1 : dig m₀ - 1 + 1 = dig m₀ := Nat.sub_add_cancel hd_top_pos
            calc (dig m₀ - 1) * p ^ m₀ + p ^ m₀ = (dig m₀ - 1 + 1) * p ^ m₀ := by ring
              _ = dig m₀ * p ^ m₀ := by rw [h1]
          have hlow_eq : (dig (m₀ - 1) + 1) * p ^ (m₀ - 1) + (p - 1) * p ^ (m₀ - 1) =
              dig (m₀ - 1) * p ^ (m₀ - 1) + p ^ m₀ := by
            calc (dig (m₀ - 1) + 1) * p ^ (m₀ - 1) + (p - 1) * p ^ (m₀ - 1)
                = dig (m₀ - 1) * p ^ (m₀ - 1) + ((p - 1) * p ^ (m₀ - 1) + p ^ (m₀ - 1)) := by ring
              _ = dig (m₀ - 1) * p ^ (m₀ - 1) + p ^ m₀ := by rw [hstep_eq]
          change (dig m₀ - 1) * p ^ m₀ + ((dig (m₀ - 1) + 1) * p ^ (m₀ - 1) +
            ∑ x ∈ ((Finset.range L).erase m₀).erase (m₀ - 1), dig x * p ^ x) +
            (p - 1) * p ^ (m₀ - 1) =
            dig m₀ * p ^ m₀ + (dig (m₀ - 1) * p ^ (m₀ - 1) +
            ∑ x ∈ ((Finset.range L).erase m₀).erase (m₀ - 1), dig x * p ^ x)
          linarith
        omega
      have hk_dig_sum : digitSum p k = ∑ m ∈ Finset.range L, f m := by
        have hkL : (Nat.digits p k).length ≤ L := Nat.le_length_digits_le p k d hk_lt.le
        rw [digitSum_eq_sum_range]
        calc ∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0
            = ∑ m ∈ Finset.range (Nat.digits p k).length, k / p ^ m % p :=
              Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 k m
          _ = ∑ m ∈ Finset.range L, k / p ^ m % p := by
              refine Finset.sum_subset (Finset.range_mono hkL) fun m _ hnot => ?_
              rw [Finset.mem_range] at hnot; push Not at hnot
              rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod]
          _ = ∑ m ∈ Finset.range L, f m := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [hk_eq, sum_digits_div_pow_mod hp2 f hf_lt m]
              simp [Finset.mem_range.1 hm]
      rw [hk_dig_sum, digitSum_eq_sum_range]
      have hm0_mem : m₀ ∈ Finset.range L := Finset.mem_range.2 hm₀_lt
      have hm1_mem : m₀ - 1 ∈ (Finset.range L).erase m₀ :=
        Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hm0_mem, ← Finset.add_sum_erase _ _ hm1_mem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hm0_mem, ← Finset.add_sum_erase _ _ hm1_mem]
      have hrest :
          ∑ x ∈ ((Finset.range L).erase m₀).erase (m₀ - 1), f x =
            ∑ x ∈ ((Finset.range L).erase m₀).erase (m₀ - 1), (Nat.digits p d).getD x 0 :=
        Finset.sum_congr rfl fun x hx => by
          have hx1 : x ≠ m₀ - 1 := Finset.ne_of_mem_erase hx
          have hx0 : x ≠ m₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [f, dig, hx0, hx1]
      rw [hrest]
      have hf0 : f m₀ = (Nat.digits p d).getD m₀ 0 - 1 := by simp [f, dig]
      have hf1 : f (m₀ - 1) = (Nat.digits p d).getD (m₀ - 1) 0 + 1 := by
        have hne : m₀ - 1 ≠ m₀ := by omega
        simp [f, dig, hne]
      rw [hf0, hf1]
      omega
  -- Apply Kummer's theorem (`sub_one_mul_multiplicity_choose_eq_sub_sum_digits`)
  have hndvd : ¬ p ^ 2 ∣ d.choose k := by
    have hkummer := sub_one_mul_multiplicity_choose_eq_sub_sum_digits (p := p) hk_lt.le
    change (p - 1) * multiplicity p (d.choose k) = digitSum p k + digitSum p (d - k) - digitSum p d
      at hkummer
    have hmult_le : multiplicity p (d.choose k) ≤ 1 := by
      have h1 : (p - 1) * multiplicity p (d.choose k) ≤ p - 1 := by
        rw [hkummer, hdig_sub]; omega
      have h2 : (p - 1) * multiplicity p (d.choose k) ≤ (p - 1) * 1 := by simpa using h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    intro hdvd2
    have hfin : FiniteMultiplicity p (d.choose k) :=
      Nat.finiteMultiplicity_iff.2 ⟨hp.out.ne_one, Nat.choose_pos hk_lt.le⟩
    have hge2 : 2 ≤ multiplicity p (d.choose k) :=
      hfin.pow_dvd_iff_le_multiplicity.1 hdvd2
    omega
  exact ⟨k, hk_ge, hk_lt, by rw [hd_sub_k]; exact dvd_mul_right _ _, hndvd⟩

/-- **Part 4 (Main Theorem A) — Total Destruction of Monic Frobenius Collapse over `ZMod (p ^ m)`**:
For every prime `p`, every `m ≥ 2`, and every `d : ℕ`, a monic shift-annihilator of degree `d`
exists over `ZMod (p ^ m)` if and only if `d < p`. -/
theorem exists_monic_shiftAnnihilator_zmod_pow_iff
    {p m d : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    (∃ (A : Finset (ZMod (p ^ m))) (c : ZMod (p ^ m) → ZMod (p ^ m)),
      IsShiftAnnihilator d (1 : ZMod (p ^ m)) A c) ↔ d < p := by
  have hp_pos : 0 < p := hp.out.pos
  have hpm_gt : p < p ^ m := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  constructor
  · rintro ⟨A, c, h⟩
    by_contra hge
    push Not at hge
    -- Push forward to ZMod (p ^ 2)
    have h2 := h.map (ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ 2)))
    rw [map_one] at h2
    obtain ⟨A', c', hA'⟩ : ∃ (A' : Finset (ZMod (p ^ 2))) (c' : ZMod (p ^ 2) → ZMod (p ^ 2)),
        IsShiftAnnihilator d (1 : ZMod (p ^ 2)) A' c' := ⟨_, _, h2⟩
    obtain ⟨k, hk_ge, hk_lt, hdvd_sub, hndvd_ch⟩ :=
      exists_kummer_le_one_congruent_mod_sub_one (p := p) hge
    let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    have hSk0 : π (∑ a ∈ A', c' a * a ^ k) = 0 :=
      zmod_sq_mul_eq_zero_imp_cast_eq_zero hndvd_ch (hA'.1 k hk_lt)
    have hpow_eq : ∀ a : ZMod p, a ^ k = a ^ d := by
      intro a
      by_cases ha : a = 0
      · rw [ha, zero_pow (by omega), zero_pow (by omega)]
      · obtain ⟨q, hq⟩ := hdvd_sub
        have hd_eq : d = k + (p - 1) * q := by omega
        rw [hd_eq, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, mul_one]
    have hSd_eq_Sk : π (∑ a ∈ A', c' a * a ^ d) = π (∑ a ∈ A', c' a * a ^ k) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hpow_eq (π a)]
    rw [hA'.2, map_one, hSk0] at hSd_eq_Sk
    exact one_ne_zero hSd_eq_Sk
  · intro hdp
    have hfac_ndvd : ¬ p ∣ d.factorial := by
      have hnot_fac : ∀ n < p, ¬ p ∣ n.factorial := by
        intro n hn
        induction n with
        | zero => exact hp.out.not_dvd_one
        | succ n ih =>
          rw [Nat.factorial_succ, hp.out.dvd_mul]
          push Not
          exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn, ih (Nat.lt_of_succ_lt hn)⟩
      exact hnot_fac d hdp
    have hcop : Nat.Coprime d.factorial (p ^ m) :=
      (hp.out.coprime_iff_not_dvd.2 hfac_ndvd).symm.pow_right m
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d.factorial (p ^ m)).2 hcop
    let A : Finset (ZMod (p ^ m)) :=
      (Finset.range (d + 1)).image (fun i : ℕ => (i : ZMod (p ^ m)))
    let c : ZMod (p ^ m) → ZMod (p ^ m) := fun x =>
      ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
        ((-1 : ZMod (p ^ m)) ^ (d - x.val) * (d.choose x.val : ZMod (p ^ m)))
    have hpm_pos : 0 < p ^ m := Nat.pow_pos hp_pos
    have : NeZero (p ^ m) := ⟨hpm_pos.ne'⟩
    have hinj : Set.InjOn (fun i : ℕ => (i : ZMod (p ^ m))) (Finset.range (d + 1)) := by
      intro i hi j hj hij
      have hi' : i < p ^ m := by rw [Finset.mem_coe, Finset.mem_range] at hi; omega
      have hj' : j < p ^ m := by rw [Finset.mem_coe, Finset.mem_range] at hj; omega
      have := congr_arg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at this
    have hsum_eval : ∀ k : ℕ, ∑ a ∈ A, c a * a ^ k =
        ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
          fwdDiff d (fun y => (y : ZMod (p ^ m)) ^ k) 0 := by
      intro k
      rw [Finset.sum_image hinj, fwdDiff_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < p ^ m := by rw [Finset.mem_range] at hi; omega
      dsimp [c]
      rw [ZMod.val_natCast_of_lt hi', zero_add]
      ring
    refine ⟨A, c, ?_, ?_⟩
    · intro k hk
      rw [hsum_eval k, (fwdDiff_pow d k 0).1 hk, mul_zero, mul_zero]
    · rw [hsum_eval d, (fwdDiff_pow d d 0).2, ← hu]
      exact Units.inv_mul u

/-- Sum of `m`-th powers in `ZMod p` for prime `p`. -/
private lemma sum_pow_zmod_prime {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    ∑ a : ZMod p, a ^ m = if 1 ≤ m ∧ (p - 1) ∣ m then (-1 : ZMod p) else 0 := by
  have hp_pos : 0 < p := hp.out.pos
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm1 : 1 ≤ m := hm_pos
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hm_pos.ne', zero_add]
    by_cases hdvd : (p - 1) ∣ m
    · simp only [hm1, hdvd, and_self, ↓reduceIte]
      have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ m = 1 := by
        intro x hx
        obtain ⟨q, rfl⟩ := hdvd
        rw [pow_mul, ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx), one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hp0 : (p : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
      have hsub : ((p - 1 : ℕ) : ZMod p) + (1 : ℕ) = (p : ZMod p) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      rw [Nat.cast_one, hp0] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
    · simp only [hdvd, and_false, ↓reduceIte]
      have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ m =
          ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
        refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro x₁ _ x₂ _ h; exact congr_arg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
        · intro u _
          exact ⟨(u : ZMod p), Finset.mem_erase.2 ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
      rw [hrest]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, ZMod.card]
      have hgm : (g : ZMod p) ^ m ≠ 1 := by
        intro h1
        have hgu : g ^ m = 1 := Units.ext (by simpa using h1)
        have hdiv := orderOf_dvd_of_pow_eq_one hgu
        rw [hord] at hdiv
        exact hdvd hdiv
      let S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m
      have hmul : (g : ZMod p) ^ m * S = S := by
        change (g : ZMod p) ^ m * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m = _
        rw [Finset.mul_sum]
        have hterm : ∀ u : (ZMod p)ˣ,
            (g : ZMod p) ^ m * (u : ZMod p) ^ m = ((g * u : (ZMod p)ˣ) : ZMod p) ^ m := by
          intro u; simp [mul_pow]
        rw [Finset.sum_congr rfl fun u _ => hterm u]
        exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
      have hfac : ((g : ZMod p) ^ m - 1) * S = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hgm)

/-- Helper: multiplying by `p` in `ZMod (p ^ 2)` depends only on the residue mod `p`. -/
private lemma mul_p_eq_of_castHom_eq {p : ℕ} [hp : Fact p.Prime] {x y : ZMod (p ^ 2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x =
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y) :
    (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * y := by
  have : NeZero (p ^ 2) := ⟨(Nat.pow_pos hp.out.pos).ne'⟩
  have hdiff : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have hval : ((x - y).val : ZMod p) = 0 := by
    have hmap : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x - y) =
        ((x - y).val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rwa [hmap] at hdiff
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (x - y).val p).1 hval
  have hmul0 : (p : ZMod (p ^ 2)) * (x - y) = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), hq, Nat.cast_mul, ← mul_assoc, ← sq, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]
  exact sub_eq_zero.1 (by rw [← mul_sub]; exact hmul0)

/-- **Part 4 (Main Theorem B) — Explicit `2p`-Point Boundary Identity mod `p ^ 2`**:
For any prime `p` and any `d : ℕ` with `digitSum p d = p` and `d % p ≠ 0` (which automatically
implies `p ≤ d`), the `2p`-point shift set `{0, 1, ..., 2p - 1}` with weights `-1` on `[0, p)`
and `+1` on `[p, 2p)` satisfies
`IsShiftAnnihilator d (-(p : ZMod (p ^ 2)) * (d % p : ZMod (p ^ 2))) A c` (with nonzero target). -/
theorem shiftAnnihilator_zmod_sq_boundary
    {p d : ℕ} [hp : Fact p.Prime] (hsum : digitSum p d = p) (hd0 : d % p ≠ 0) :
    IsShiftAnnihilator d (-(p : ZMod (p ^ 2)) * (d % p : ZMod (p ^ 2)))
      ((Finset.range (2 * p)).image (fun i : ℕ => (i : ZMod (p ^ 2))))
      (fun x => if x.val < p then -1 else if x.val < 2 * p then 1 else 0) ∧
    (-(p : ZMod (p ^ 2)) * (d % p : ZMod (p ^ 2)) ≠ 0) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  have hpd : p ≤ d := by
    by_contra hlt
    push Not at hlt
    have hdiv0 : d / p = 0 := Nat.div_eq_of_lt hlt
    have hH := digitSum_sub_mod_eq_digitSum_div hp2 d
    rw [hdiv0] at hH
    have h0 : digitSum p 0 = 0 := by simp [digitSum]
    rw [h0] at hH
    have hmod_lt : d % p < p := Nat.mod_lt d hp_pos
    omega
  have h2p_le : 2 * p ≤ p ^ 2 := by nlinarith
  have : NeZero (p ^ 2) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  let A : Finset (ZMod (p ^ 2)) :=
    (Finset.range (2 * p)).image (fun i : ℕ => (i : ZMod (p ^ 2)))
  let c : ZMod (p ^ 2) → ZMod (p ^ 2) := fun x =>
    if x.val < p then -1 else if x.val < 2 * p then 1 else 0
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod (p ^ 2))) (Finset.range (2 * p)) := by
    intro i hi j hj hij
    have hi' : i < p ^ 2 := lt_of_lt_of_le (Finset.mem_range.1 hi) h2p_le
    have hj' : j < p ^ 2 := lt_of_lt_of_le (Finset.mem_range.1 hj) h2p_le
    have := congr_arg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at this
  -- Compute S(k) = ∑ a ∈ A, c a * a ^ k explicitly for every k : ℕ
  have hSk : ∀ k : ℕ, ∑ a ∈ A, c a * a ^ k =
      if 2 ≤ k ∧ (p - 1) ∣ (k - 1) then -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) else 0 := by
    intro k
    have hsplit : ∑ a ∈ A, c a * a ^ k =
        ∑ a ∈ Finset.range p, (((a + p : ℕ) : ZMod (p ^ 2)) ^ k - (a : ZMod (p ^ 2)) ^ k) := by
      rw [Finset.sum_image hinj]
      have h2p : 2 * p = p + p := two_mul p
      rw [h2p, Finset.sum_range_add]
      have hfirst : ∑ x ∈ Finset.range p, c (x : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) ^ k =
          ∑ x ∈ Finset.range p, -((x : ZMod (p ^ 2)) ^ k) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x < p := Finset.mem_range.1 hx
        have hx2 : x < p ^ 2 := lt_of_lt_of_le (by omega) h2p_le
        simp only [c, ZMod.val_natCast_of_lt hx2, hx', ↓reduceIte, neg_one_mul]
      have hsecond : ∑ x ∈ Finset.range p, c ((p + x : ℕ) : ZMod (p ^ 2)) * ((p + x : ℕ) : ZMod (p ^ 2)) ^ k =
          ∑ x ∈ Finset.range p, ((x + p : ℕ) : ZMod (p ^ 2)) ^ k := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x < p := Finset.mem_range.1 hx
        have hpx2 : p + x < p ^ 2 := lt_of_lt_of_le (by omega) h2p_le
        have hlt2p : p + x < 2 * p := by omega
        have hnotlt : ¬ p + x < p := by omega
        simp only [c, ZMod.val_natCast_of_lt hpx2, hnotlt, hlt2p, ↓reduceIte, one_mul]
        rw [add_comm]
      rw [hfirst, hsecond, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · -- First-order binomial expansion mod p^2: (a + p)^k - a^k = p * k * a^(k - 1)
      have hbinom : ∀ a : ℕ,
          ((a + p : ℕ) : ZMod (p ^ 2)) ^ k - (a : ZMod (p ^ 2)) ^ k =
            (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (k - 1) := by
        intro a
        rw [Nat.cast_add, add_comm (a : ZMod (p ^ 2)), add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          add_sub_cancel_right]
        have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
        rw [hrange, Finset.sum_range_succ']
        have hhigher : ∑ j ∈ Finset.range (k - 1),
            (p : ZMod (p ^ 2)) ^ (j + 1 + 1) * (a : ZMod (p ^ 2)) ^ (k - (j + 1 + 1)) *
              (k.choose (j + 1 + 1) : ZMod (p ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hpj : (p : ZMod (p ^ 2)) ^ (j + 1 + 1) = 0 := by
            have heq : j + 1 + 1 = 2 + j := by omega
            rw [heq, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
          rw [hpj, zero_mul, zero_mul]
        rw [hhigher, zero_add]
        simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
        ring
      have hsum_p : ∑ a ∈ Finset.range p,
          (((a + p : ℕ) : ZMod (p ^ 2)) ^ k - (a : ZMod (p ^ 2)) ^ k) =
          (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) * ∑ a ∈ Finset.range p, (a : ZMod (p ^ 2)) ^ (k - 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hbinom a]; ring
      rw [hsum_p]
      let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      have hcast_sum : π (∑ a ∈ Finset.range p, (a : ZMod (p ^ 2)) ^ (k - 1)) =
          ∑ a : ZMod p, a ^ (k - 1) := by
        rw [map_sum]
        have h1 : ∑ a ∈ Finset.range p, π ((a : ZMod (p ^ 2)) ^ (k - 1)) =
            ∑ a ∈ Finset.range p, (a : ZMod p) ^ (k - 1) :=
          Finset.sum_congr rfl fun a _ => by rw [map_pow, map_natCast]
        rw [h1]
        refine Finset.sum_bij (fun a _ => (a : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a ha b hb hab
          have ha' : a < p := Finset.mem_range.1 ha
          have hb' : b < p := Finset.mem_range.1 hb
          have := congr_arg ZMod.val hab
          rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
        · intro x _
          exact ⟨x.val, Finset.mem_range.2 x.val_lt, ZMod.natCast_zmod_val x⟩
      have hcast_eval := sum_pow_zmod_prime (p := p) (k - 1)
      split_ifs with hcond
      · have hcond' : 1 ≤ k - 1 ∧ (p - 1) ∣ (k - 1) := ⟨by omega, hcond.2⟩
        have hpi : π ((k : ZMod (p ^ 2)) * ∑ a ∈ Finset.range p, (a : ZMod (p ^ 2)) ^ (k - 1)) =
            π (-(k : ZMod (p ^ 2))) := by
          rw [map_mul, hcast_sum, hcast_eval, map_neg]
          simp only [hcond', and_self, ↓reduceIte, mul_neg_one]
        rw [mul_p_eq_of_castHom_eq hpi]
        ring
      · have hcond' : ¬ (1 ≤ k - 1 ∧ (p - 1) ∣ (k - 1)) := fun h => hcond ⟨by omega, h.2⟩
        have hpi : π ((k : ZMod (p ^ 2)) * ∑ a ∈ Finset.range p, (a : ZMod (p ^ 2)) ^ (k - 1)) =
            π 0 := by
          rw [map_mul, hcast_sum, hcast_eval, map_zero]
          simp only [hcond', ↓reduceIte, mul_zero]
        rw [mul_p_eq_of_castHom_eq hpi, mul_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk
    rw [hSk k]
    split_ifs with hcond
    · rcases hcond with ⟨hk2, hdvd_k1⟩
      -- Need p ∣ d.choose k * k
      have hpk : p ∣ d.choose k * k := by
        by_contra hnd
        rw [hp.out.dvd_mul] at hnd
        push Not at hnd
        rcases hnd with ⟨hnd_ch, hnd_k⟩
        have hkle : ∀ m, k / p ^ m % p ≤ d / p ^ m % p :=
          (not_dvd_choose_iff_digits_le d k).1 hnd_ch
        have hdig_lt : digitSum p k < digitSum p d := by
          have hL : (Nat.digits p k).length ≤ (Nat.digits p d).length :=
            Nat.le_length_digits_le p k d hk.le
          have hsk : digitSum p k = ∑ m ∈ Finset.range (Nat.digits p d).length, k / p ^ m % p := by
            rw [digitSum_eq_sum_range]
            calc ∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0
                = ∑ m ∈ Finset.range (Nat.digits p k).length, k / p ^ m % p :=
                  Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 k m
              _ = ∑ m ∈ Finset.range (Nat.digits p d).length, k / p ^ m % p := by
                  refine Finset.sum_subset (Finset.range_mono hL) fun m _ hnot => ?_
                  rw [Finset.mem_range] at hnot; push Not at hnot
                  rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod]
          have hsd : digitSum p d = ∑ m ∈ Finset.range (Nat.digits p d).length, d / p ^ m % p := by
            rw [digitSum_eq_sum_range]
            exact Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 d m
          rw [hsk, hsd]
          have hex : ∃ m ∈ Finset.range (Nat.digits p d).length, k / p ^ m % p < d / p ^ m % p := by
            by_contra hall
            push Not at hall
            have heq_all : ∀ m < (Nat.digits p d).length, k / p ^ m % p = d / p ^ m % p :=
              fun m hm => le_antisymm (hkle m) (hall m (Finset.mem_range.2 hm))
            have hkeq : k = d := by
              have h1 : k = ∑ m ∈ Finset.range (Nat.digits p d).length, (k / p ^ m % p) * p ^ m := by
                calc k = ∑ m ∈ Finset.range (Nat.digits p k).length, ((Nat.digits p k).getD m 0) * p ^ m :=
                      eq_sum_digits_pow (b := p) k
                  _ = ∑ m ∈ Finset.range (Nat.digits p k).length, (k / p ^ m % p) * p ^ m :=
                      Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
                  _ = ∑ m ∈ Finset.range (Nat.digits p d).length, (k / p ^ m % p) * p ^ m := by
                      refine Finset.sum_subset (Finset.range_mono hL) fun m _ hnot => ?_
                      rw [Finset.mem_range] at hnot; push Not at hnot
                      rw [div_pow_eq_zero_of_digits_length_le hp2 k m hnot, Nat.zero_mod, zero_mul]
              rw [h1]
              conv_rhs => rw [eq_sum_digits_pow (b := p) d]
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [digits_getD_eq_div_mod hp2, heq_all m (Finset.mem_range.1 hm)]
            omega
          exact Finset.sum_lt_sum (fun m _ => hkle m) hex
        rw [hsum] at hdig_lt
        have hdig_pos : 1 ≤ digitSum p k := by
          by_contra h0
          push Not at h0
          have hsum0 : digitSum p k = 0 := by omega
          have hk0 : k = 0 := by
            rw [eq_sum_digits_pow (b := p) k]
            refine Finset.sum_eq_zero fun m hm => ?_
            have hle : (Nat.digits p k).getD m 0 ≤ digitSum p k := by
              rw [digitSum_eq_sum_range]
              exact Finset.single_le_sum (f := fun i => (Nat.digits p k).getD i 0)
                (fun _ _ => Nat.zero_le _) hm
            have : (Nat.digits p k).getD m 0 = 0 := by omega
            rw [this, zero_mul]
          omega
        have hmod1 : digitSum p k ≡ 1 [MOD (p - 1)] := by
          have h1 := (modEq_digitSum hp2 k).symm
          have h2 : k ≡ 1 [MOD (p - 1)] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).2 hdvd_k1).symm
          exact h1.trans h2
        have hdig1 : digitSum p k = 1 := by
          by_cases hp3 : p = 2
          · omega
          · have hlt_mod : digitSum p k - 1 < p - 1 := by omega
            have hdvd1 : (p - 1) ∣ (digitSum p k - 1) :=
              (Nat.modEq_iff_dvd' hdig_pos).1 hmod1.symm
            have hsub0 : digitSum p k - 1 = 0 := by
              by_contra hne
              have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd1
              omega
            omega
        -- digitSum p k = 1 implies k = p ^ m for some m; since k ≥ 2, m ≥ 1 so p ∣ k
        have hk_mod0 : k % p = 0 := by
          by_contra hmod_ne
          have hd0_pos : 1 ≤ k % p := Nat.pos_of_ne_zero hmod_ne
          have hkL_pos : 0 < (Nat.digits p k).length := by
            by_contra hlen0
            have hlen : (Nat.digits p k).length = 0 := by omega
            have hk_lt1 : k < p ^ 0 := hlen ▸ Nat.lt_base_pow_length_digits hp.out.one_lt
            simp only [pow_zero] at hk_lt1
            omega
          have hdig0 : (Nat.digits p k).getD 0 0 = k % p := by
            simpa using digits_getD_eq_div_mod hp2 k 0
          have hdig0_le : (Nat.digits p k).getD 0 0 ≤ digitSum p k := by
            rw [digitSum_eq_sum_range]
            exact Finset.single_le_sum (f := fun i => (Nat.digits p k).getD i 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hkL_pos)
          have hdig0_eq1 : (Nat.digits p k).getD 0 0 = 1 := by omega
          have hother0 : ∀ m ∈ Finset.range (Nat.digits p k).length, m ≠ 0 →
              (Nat.digits p k).getD m 0 = 0 := by
            intro m hm hm0
            have hsum_split : digitSum p k =
                (Nat.digits p k).getD 0 0 +
                ∑ i ∈ (Finset.range (Nat.digits p k).length).erase 0, (Nat.digits p k).getD i 0 := by
              rw [digitSum_eq_sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hkL_pos)]
            have hrest0 : ∑ i ∈ (Finset.range (Nat.digits p k).length).erase 0,
                (Nat.digits p k).getD i 0 = 0 := by omega
            have hle := Finset.single_le_sum (f := fun i => (Nat.digits p k).getD i 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hm0, hm⟩)
            omega
          have hk_eq1 : k = 1 := by
            rw [eq_sum_digits_pow (b := p) k,
              ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hkL_pos)]
            have hrest0 : ∑ i ∈ (Finset.range (Nat.digits p k).length).erase 0,
                (Nat.digits p k).getD i 0 * p ^ i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                rw [hother0 i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), zero_mul]
            rw [hrest0, add_zero, hdig0_eq1, pow_zero, mul_one]
          omega
        exact hnd_k (Nat.dvd_of_mod_eq_zero hk_mod0)
      obtain ⟨q, hq⟩ := hpk
      calc (d.choose k : ZMod (p ^ 2)) * (-(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
          = -(p : ZMod (p ^ 2)) * ((d.choose k * k : ℕ) : ZMod (p ^ 2)) := by
            rw [Nat.cast_mul]; ring
        _ = -(p : ZMod (p ^ 2)) * ((p * q : ℕ) : ZMod (p ^ 2)) := by rw [hq]
        _ = -(((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (q : ZMod (p ^ 2))) := by
            rw [Nat.cast_mul, Nat.cast_pow]; ring
        _ = 0 := by rw [ZMod.natCast_self, zero_mul, neg_zero]
    · rw [mul_zero]
  · rw [hSk d]
    have hd2 : 2 ≤ d := le_trans hp2 hpd
    have hd_mod : (p - 1) ∣ (d - 1) := by
      have h1 : d ≡ p [MOD (p - 1)] := by
        have := modEq_digitSum hp2 d
        rwa [hsum] at this
      have h2 : p ≡ 1 [MOD (p - 1)] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
      exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).1 (h1.trans h2).symm
    simp only [hd2, hd_mod, and_self, ↓reduceIte]
    have hd_divmod : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
    conv_lhs => rw [hd_divmod, Nat.cast_add, Nat.cast_mul]
    have hp2_0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    linear_combination -((d / p : ℕ) : ZMod (p ^ 2)) * hp2_0
  · intro h0
    have h0' : ((p * (d % p) : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [Nat.cast_mul]; linear_combination -h0
    have hdvd : p ^ 2 ∣ p * (d % p) := (ZMod.natCast_eq_zero_iff _ _).1 h0'
    have hdvd' : p ∣ d % p := by
      rw [sq] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hp_pos).1 hdvd
    exact hd0 (Nat.eq_zero_of_dvd_of_lt hdvd' (Nat.mod_lt d hp_pos))

/-- Helper: in `ZMod (p ^ 2)`, the Euler congruence `a ^ k = a ^ d` holds for all `a`
whenever `2 ≤ k`, `2 ≤ d`, and `p * (p - 1) ∣ (d - k)`. -/
private lemma zmod_sq_pow_eq_of_totient_dvd {p k d : ℕ} [hp : Fact p.Prime]
    (hk : 2 ≤ k) (hd : 2 ≤ d) (hkle : k ≤ d) (hdvd : p * (p - 1) ∣ (d - k))
    (a : ZMod (p ^ 2)) : a ^ k = a ^ d := by
  have : NeZero (p ^ 2) := ⟨(Nat.pow_pos hp.out.pos).ne'⟩
  by_cases hpa : p ∣ a.val
  · obtain ⟨q, hq⟩ := hpa
    have ha2 : a ^ 2 = 0 := by
      rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    have hpow0 : ∀ n ≥ 2, a ^ n = 0 := fun n hn => by
      have : n = 2 + (n - 2) := by omega
      rw [this, pow_add, ha2, zero_mul]
    rw [hpow0 k hk, hpow0 d hd]
  · have hcop : Nat.Coprime a.val (p ^ 2) :=
      (hp.out.coprime_iff_not_dvd.2 hpa).symm.pow_right 2
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a.val (p ^ 2)).2 hcop
    have hu_eq : (u : ZMod (p ^ 2)) = a := by rw [hu, ZMod.natCast_zmod_val]
    have htot : Nat.totient (p ^ 2) = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp.out (by decide : 0 < 2)]
      simp
    have hpow1 : a ^ (p * (p - 1)) = 1 := by
      rw [← htot, ← hu_eq]
      have := ZMod.pow_totient u
      exact congr_arg (fun x : (ZMod (p ^ 2))ˣ => (x : ZMod (p ^ 2))) this
    obtain ⟨q, hq⟩ := hdvd
    have hd_eq : d = k + p * (p - 1) * q := by omega
    rw [hd_eq, pow_add, pow_mul, hpow1, one_pow, mul_one]

/-- Helper: universal Fermat-quotient cancellation congruence in `ZMod (p ^ 2)`.
For EVERY `a : ZMod (p ^ 2)` and `2 ≤ k₁, k₂, d` with `d = k₁ + m₁ * (p - 1)` and
`d = k₂ + m₂ * (p - 1)` (`m₂ ≤ m₁`):
`((m₁ - m₂ : ℕ) : ZMod (p ^ 2)) * a ^ d = (m₁ : ZMod (p ^ 2)) * a ^ k₂ - (m₂ : ZMod (p ^ 2)) * a ^ k₁`. -/
private lemma zmod_sq_fermat_quotient_cancel {p k₁ k₂ d m₁ m₂ : ℕ} [hp : Fact p.Prime]
    (hk1 : 2 ≤ k₁) (hk2 : 2 ≤ k₂) (hd : 2 ≤ d) (hm : m₂ ≤ m₁)
    (heq1 : d = k₁ + m₁ * (p - 1)) (heq2 : d = k₂ + m₂ * (p - 1))
    (a : ZMod (p ^ 2)) :
    ((m₁ - m₂ : ℕ) : ZMod (p ^ 2)) * a ^ d =
      (m₁ : ZMod (p ^ 2)) * a ^ k₂ - (m₂ : ZMod (p ^ 2)) * a ^ k₁ := by
  have : NeZero (p ^ 2) := ⟨(Nat.pow_pos hp.out.pos).ne'⟩
  by_cases hpa : p ∣ a.val
  · obtain ⟨q, hq⟩ := hpa
    have ha2 : a ^ 2 = 0 := by
      rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    have hpow0 : ∀ n ≥ 2, a ^ n = 0 := fun n hn => by
      have : n = 2 + (n - 2) := by omega
      rw [this, pow_add, ha2, zero_mul]
    rw [hpow0 d hd, hpow0 k₁ hk1, hpow0 k₂ hk2]
    ring
  · have hcop : Nat.Coprime a.val (p ^ 2) :=
      (hp.out.coprime_iff_not_dvd.2 hpa).symm.pow_right 2
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a.val (p ^ 2)).2 hcop
    have hu_eq : (u : ZMod (p ^ 2)) = a := by rw [hu, ZMod.natCast_zmod_val]
    let ε : ZMod (p ^ 2) := a ^ (p - 1) - 1
    have hε_sq : ε ^ 2 = 0 := by
      let π : ZMod (p ^ 2) →+* ZMod p :=
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      have hπa_ne : π a ≠ 0 := by
        intro h0
        have hmap : π a = (a.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a]
          rw [map_natCast]
        rw [hmap] at h0
        exact hpa ((ZMod.natCast_eq_zero_iff a.val p).1 h0)
      have hπε0 : π ε = 0 := by
        simp only [ε, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hπa_ne, sub_self]
      have hεval : (ε.val : ZMod p) = 0 := by
        have hmap : π ε = (ε.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ε]
          rw [map_natCast]
        rwa [hmap] at hπε0
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff ε.val p).1 hεval
      rw [← ZMod.natCast_zmod_val ε, hq, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    have h1sub : ∀ n : ℕ, (1 - ε) ^ n = 1 - (n : ZMod (p ^ 2)) * ε := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ (1 - ε) n, ih, Nat.cast_add, Nat.cast_one]
        linear_combination (n : ZMod (p ^ 2)) * hε_sq
    have hpow_step : a ^ (p - 1) = 1 + ε := by dsimp [ε]; ring
    have hmul_inv : a ^ (p - 1) * (1 - ε) = 1 := by
      rw [hpow_step]; linear_combination -hε_sq
    have hak : ∀ k m : ℕ, d = k + m * (p - 1) →
        a ^ k = a ^ d * (1 - (m : ZMod (p ^ 2)) * ε) := by
      intro k m heq
      rw [← h1sub m, heq, pow_add, mul_comm m, pow_mul, mul_assoc, ← mul_pow,
        hmul_inv, one_pow, mul_one]
    rw [hak k₁ m₁ heq1, hak k₂ m₂ heq2, Nat.cast_sub hm]
    ring

/-- Helper: whenever `digitSum p d ≤ p` and `H(d) := digitSum p d - d % p ≤ p - 1`,
the exact target `γ = (p : ZMod (p ^ 2))` is achievable over `ZMod (p ^ 2)`. -/
private lemma exists_shiftAnnihilator_zmod_sq_p_of_tier1
    {p d : ℕ} [hp : Fact p.Prime]
    (hsum_le : digitSum p d ≤ p) (hH_le : digitSum p d - d % p ≤ p - 1) :
    ∃ (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
      IsShiftAnnihilator d (p : ZMod (p ^ 2)) A c := by
  have hp_pos : 0 < p := hp.out.pos
  have : NeZero (p ^ 2) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  by_cases hsum_eq : digitSum p d = p
  · have hd0 : d % p ≠ 0 := by omega
    obtain ⟨hbd, _⟩ := shiftAnnihilator_zmod_sq_boundary hsum_eq hd0
    have hndvd : ¬ p ∣ d % p :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) (Nat.mod_lt d hp_pos)
    have hcop : Nat.Coprime (d % p) (p ^ 2) :=
      (hp.out.coprime_iff_not_dvd.2 hndvd).symm.pow_right 2
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (d % p) (p ^ 2)).2 hcop
    have hsc := hbd.scale_weights (-((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)))
    have hγ : -((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
        (-(p : ZMod (p ^ 2)) * (d % p : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
      rw [← hu]
      have hinv : ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) = 1 :=
        Units.inv_mul u
      calc -((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
            (-(p : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)))
          = (p : ZMod (p ^ 2)) *
              (((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (u : ZMod (p ^ 2))) := by ring
        _ = (p : ZMod (p ^ 2)) := by rw [hinv, mul_one]
    rw [hγ] at hsc
    exact ⟨_, _, hsc⟩
  · -- Subcase: digitSum p d ≤ p - 1; lift a ZMod p annihilator and scale by p
    have hsum_lt : digitSum p d ≤ p - 1 := by omega
    have hff : ∃ (A₀ : Finset (ZMod p)) (c₀ : ZMod p → ZMod p),
        IsShiftAnnihilator d (1 : ZMod p) A₀ c₀ := by
      rw [exists_shiftAnnihilator_finiteField_iff (p := p) (r := 1) (by rw [ZMod.card, pow_one])]
      refine ⟨⟨0, by decide⟩, ?_⟩
      have hwt : rotatedWeight p (stridedDigitSum p 1 d) ⟨0, by decide⟩ = digitSum p d := by
        unfold rotatedWeight stridedDigitSum
        simp only [Fin.sum_univ_one, Fin.val_zero, Nat.mod_one, pow_zero,
          mul_one, ↓reduceIte]
        exact (digitSum_eq_sum_range p d).symm
      rw [hwt, pow_one]
      exact hsum_lt
    obtain ⟨A₀, c₀, hA₀⟩ := hff
    let lift : ZMod p → ZMod (p ^ 2) := fun x => (x.val : ZMod (p ^ 2))
    let A : Finset (ZMod (p ^ 2)) := A₀.image lift
    let π : ZMod (p ^ 2) →+* ZMod p :=
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    let c : ZMod (p ^ 2) → ZMod (p ^ 2) := fun x =>
      (p : ZMod (p ^ 2)) * ((c₀ (π x)).val : ZMod (p ^ 2))
    have hlift_inj : Function.Injective lift := by
      intro x y hxy
      have hx : x.val < p ^ 2 := lt_of_lt_of_le x.val_lt (by nlinarith)
      have hy : y.val < p ^ 2 := lt_of_lt_of_le y.val_lt (by nlinarith)
      have hv := congr_arg ZMod.val hxy
      simp only [lift, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
      exact ZMod.val_injective p hv
    have hπ_lift : ∀ x : ZMod p, π (lift x) = x := fun x => by
      simp only [lift, π, map_natCast, ZMod.natCast_zmod_val]
    have hsum_A : ∀ k : ℕ, ∑ a ∈ A, c a * a ^ k =
        (p : ZMod (p ^ 2)) * ∑ x ∈ A₀, ((c₀ x).val : ZMod (p ^ 2)) * (lift x) ^ k := by
      intro k
      rw [Finset.sum_image (fun x _ y _ h => hlift_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [c]
      rw [hπ_lift x]
      ring
    refine ⟨A, c, ?_, ?_⟩
    · intro k hk
      rw [hsum_A k, mul_left_comm]
      have hπ0 : π ((d.choose k : ZMod (p ^ 2)) *
          ∑ x ∈ A₀, ((c₀ x).val : ZMod (p ^ 2)) * (lift x) ^ k) = π 0 := by
        rw [map_mul, map_natCast, map_sum, map_zero]
        have h1 : ∑ x ∈ A₀, π (((c₀ x).val : ZMod (p ^ 2)) * (lift x) ^ k) =
            ∑ x ∈ A₀, c₀ x * x ^ k := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_mul, map_natCast, ZMod.natCast_zmod_val, map_pow, hπ_lift]
        rw [h1]
        exact hA₀.1 k hk
      rw [mul_p_eq_of_castHom_eq hπ0, mul_zero]
    · rw [hsum_A d]
      have hπ1 : π (∑ x ∈ A₀, ((c₀ x).val : ZMod (p ^ 2)) * (lift x) ^ d) = π 1 := by
        rw [map_sum, map_one]
        have h1 : ∑ x ∈ A₀, π (((c₀ x).val : ZMod (p ^ 2)) * (lift x) ^ d) =
            ∑ x ∈ A₀, c₀ x * x ^ d := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_mul, map_natCast, ZMod.natCast_zmod_val, map_pow, hπ_lift]
        rw [h1]
        exact hA₀.2
      rw [mul_p_eq_of_castHom_eq hπ1, mul_one]

/-- Helper: in Tier 2 (`p + 1 ≤ digitSum p d ∨ p ≤ H(d)`), every shift-annihilator over
`ZMod (p ^ 2)` forces `γ = 0`. -/
private lemma zmod_sq_shiftAnnihilator_eq_zero_of_tier2
    {p d : ℕ} [hp : Fact p.Prime]
    (htier2 : p + 1 ≤ digitSum p d ∨ p ≤ digitSum p d - d % p)
    {γ : ZMod (p ^ 2)} {A : Finset (ZMod (p ^ 2))} {c : ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hA : IsShiftAnnihilator d γ A c) : γ = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  have : NeZero (p ^ 2) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have hH_eq : digitSum p d - d % p = digitSum p (d / p) :=
    digitSum_sub_mod_eq_digitSum_div hp2 d
  have hpd : p ≤ d := by
    by_contra hlt
    push Not at hlt
    have hdiv0 : d / p = 0 := Nat.div_eq_of_lt hlt
    have hH0 : digitSum p d - d % p = 0 := by rw [hH_eq, hdiv0]; simp [digitSum]
    have hmod_lt : d % p < p := Nat.mod_lt d hp_pos
    rcases htier2 with h1 | h2 <;> omega
  have hd : 2 ≤ d := le_trans hp2 hpd
  by_cases hH : p ≤ digitSum p d - d % p
  · -- Case 2A: H = digitSum p (d / p) ≥ p (Euler congruence mod p ^ 2)
    let q := d / p
    have hq_dig : p ≤ digitSum p q := by dsimp [q]; omega
    let Lq := (Nat.digits p q).length
    have he_le_sum : p - 1 ≤ ∑ m ∈ Finset.range Lq, (Nat.digits p q).getD m 0 := by
      rw [← digitSum_eq_sum_range]; omega
    obtain ⟨g, hg_le, hg_sum⟩ := exists_sub_le_sum (Finset.range Lq)
      (fun m => (Nat.digits p q).getD m 0) (p - 1) he_le_sum
    let e : ℕ := ∑ m ∈ Finset.range Lq, g m * p ^ m
    let k' : ℕ := ∑ m ∈ Finset.range Lq, ((Nat.digits p q).getD m 0 - g m) * p ^ m
    have hk'_add_e : k' + e = q := by
      rw [eq_sum_digits_pow (b := p) q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← add_mul, Nat.sub_add_cancel (hg_le m hm)]
    have he_pos : 0 < e := by
      obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ m ∈ Finset.range Lq, g m ≠ 0 by rw [hg_sum]; omega)
      exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hm_ne) (Nat.pow_pos hp_pos))
        (Finset.single_le_sum (f := fun x => g x * p ^ x) (fun _ _ => Nat.zero_le _) hm)
    have hk'_pos : 0 < k' := by
      have hlt_sum : ∑ m ∈ Finset.range Lq, g m <
          ∑ m ∈ Finset.range Lq, (Nat.digits p q).getD m 0 := by
        rw [hg_sum, ← digitSum_eq_sum_range]; omega
      have hex : ∃ m ∈ Finset.range Lq, g m < (Nat.digits p q).getD m 0 := by
        by_contra hall
        push Not at hall
        have := Finset.sum_le_sum hall
        omega
      obtain ⟨m, hm, hmlt⟩ := hex
      exact lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pow_pos hp_pos))
        (Finset.single_le_sum (f := fun x => ((Nat.digits p q).getD x 0 - g x) * p ^ x)
          (fun _ _ => Nat.zero_le _) hm)
    let k : ℕ := d % p + p * k'
    have hd_eq_k : d = k + p * e := by
      have h1 : d = d % p + p * q := by rw [add_comm]; exact (Nat.div_add_mod d p).symm
      calc d = d % p + p * (k' + e) := by rw [hk'_add_e, ← h1]
        _ = k + p * e := by dsimp [k]; ring
    have hk_ge2 : 2 ≤ k := by
      dsimp [k]
      have : p ≤ p * k' := Nat.le_mul_of_pos_right p hk'_pos
      omega
    have hk_lt : k < d := by nlinarith
    have hdvd_e : (p - 1) ∣ e := by
      have hmod : e ≡ ∑ m ∈ Finset.range Lq, g m [MOD (p - 1)] := by
        have hb1 : p ≡ 1 [MOD (p - 1)] :=
          ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
        have hgen : ∀ n, (∑ m ∈ Finset.range n, g m * p ^ m) ≡
            (∑ m ∈ Finset.range n, g m) [MOD (p - 1)] := by
          intro n
          induction n with
          | zero => simp [Nat.ModEq.refl]
          | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            refine ih.add ?_
            have hpow := hb1.pow n
            rw [one_pow] at hpow
            simpa using Nat.ModEq.mul_left (g n) hpow
        exact hgen Lq
      rw [hg_sum] at hmod
      exact Nat.modEq_zero_iff_dvd.1 (hmod.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
    have hdvd_tot : p * (p - 1) ∣ (d - k) := by
      have hsub : d - k = p * e := by omega
      rw [hsub]
      exact mul_dvd_mul_left p hdvd_e
    have hndvd_ch : ¬ p ∣ d.choose k := by
      rw [not_dvd_choose_iff_digits_le]
      intro m
      cases m with
      | zero =>
        simp only [pow_zero, Nat.div_one, k, Nat.add_mul_mod_self_left,
          Nat.mod_mod_of_dvd _ dvd_rfl, le_rfl]
      | succ m =>
        have hk_div : k / p ^ (m + 1) % p = k' / p ^ m % p := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have h1 : k / p = k' := by
            dsimp [k]
            rw [add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (Nat.mod_lt d hp_pos), add_zero]
          rw [h1]
        have hd_div : d / p ^ (m + 1) % p = q / p ^ m % p := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hk_div, hd_div]
        have hk'dig_lt : ∀ x < Lq, (Nat.digits p q).getD x 0 - g x < p := fun x _ =>
          lt_of_le_of_lt (Nat.sub_le _ _) (digits_getD_lt_base hp2 q x)
        rw [sum_digits_div_pow_mod hp2 (fun x => (Nat.digits p q).getD x 0 - g x) hk'dig_lt m]
        split_ifs with hmLq
        · rw [← digits_getD_eq_div_mod hp2]; exact Nat.sub_le _ _
        · exact Nat.zero_le _
    have hSk0 : ∑ a ∈ A, c a * a ^ k = 0 :=
      zmod_sq_eq_zero_of_not_dvd_mul hndvd_ch (hA.1 k hk_lt)
    have hpow_eq : ∀ a : ZMod (p ^ 2), a ^ k = a ^ d :=
      zmod_sq_pow_eq_of_totient_dvd hk_ge2 hd hk_lt.le hdvd_tot
    rw [← hA.2]
    calc ∑ a ∈ A, c a * a ^ d = ∑ a ∈ A, c a * a ^ k :=
          Finset.sum_congr rfl fun a _ => by rw [hpow_eq a]
      _ = 0 := hSk0
  · -- Case 2B: H ≤ p - 1 and digitSum p d ≥ p + 1 (Fermat-quotient cancellation mod p ^ 2)
    push Not at hH
    have hH_le : digitSum p d - d % p ≤ p - 1 := by omega
    have hsum_ge : p + 1 ≤ digitSum p d := htier2.resolve_right (by omega)
    have hd0_lt : d % p < p := Nat.mod_lt d hp_pos
    have hH_ge2 : 2 ≤ digitSum p d - d % p := by omega
    have hd0_ge2 : 2 ≤ d % p := by omega
    have hp3 : 3 ≤ p := by omega
    let H := digitSum p d - d % p
    let L := (p - 1) - H
    have hL_le : L + 2 ≤ d % p := by omega
    let len := (Nat.digits p d).length
    have hlen_ge2 : 2 ≤ len := by
      by_contra hlt
      push Not at hlt
      have hlt_pow : d < p ^ len := Nat.lt_base_pow_length_digits hp.out.one_lt
      have hpow_le : p ^ len ≤ p ^ 1 := Nat.pow_le_pow_right hp_pos (by omega)
      rw [pow_one] at hpow_le
      have hq0 : d / p = 0 := Nat.div_eq_of_lt (by omega)
      have hH0 : H = 0 := by dsimp [H]; rw [hH_eq, hq0]; simp [digitSum]
      omega
    let j₀ := len - 1
    have hj₀_pos : 1 ≤ j₀ := by omega
    have hj₀_lt : j₀ < len := by omega
    have htop_pos : 1 ≤ d / p ^ j₀ % p := by
      rw [← digits_getD_eq_div_mod hp2]
      have hne : Nat.digits p d ≠ [] := by
        intro hnil
        have hlen0 : len = 0 := by dsimp [len]; simp [hnil]
        omega
      have hlast := Nat.getLast_digit_ne_zero p (by omega : d ≠ 0)
      have hget : (Nat.digits p d).getD j₀ 0 = (Nat.digits p d).getLast hne := by
        rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀_lt]
        rfl
      rw [hget]
      exact Nat.pos_of_ne_zero hlast
    have hd_ge_pj0 : p ^ j₀ ≤ d := by
      calc p ^ j₀ = 1 * p ^ j₀ := (one_mul _).symm
        _ ≤ ((Nat.digits p d).getD j₀ 0) * p ^ j₀ := by
            rw [digits_getD_eq_div_mod hp2]; exact Nat.mul_le_mul_right _ htop_pos
        _ ≤ ∑ m ∈ Finset.range len, ((Nat.digits p d).getD m 0) * p ^ m :=
            Finset.single_le_sum (f := fun m => ((Nat.digits p d).getD m 0) * p ^ m)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj₀_lt)
        _ = d := (eq_sum_digits_pow (b := p) d).symm
    let k₁ := d % p - L
    let k₂ := (d % p - L - 1) + p ^ j₀
    have hk1_ge2 : 2 ≤ k₁ := by omega
    have hk2_ge2 : 2 ≤ k₂ := by
      have : p ≤ p ^ j₀ := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j₀ := Nat.pow_le_pow_right hp_pos hj₀_pos
      omega
    have hk1_lt_k2 : k₁ < k₂ := by
      have : p ≤ p ^ j₀ := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j₀ := Nat.pow_le_pow_right hp_pos hj₀_pos
      omega
    have hndvd_k1 : ¬ p ∣ d.choose k₁ := by
      rw [not_dvd_choose_iff_digits_le]
      intro m
      cases m with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        rw [Nat.mod_eq_of_lt (by omega : k₁ < p)]
        omega
      | succ m =>
        have hk1_lt_pow : k₁ < p ^ (m + 1) := by
          have : p ≤ p ^ (m + 1) := by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp_pos (Nat.succ_pos m)
          omega
        rw [Nat.div_eq_of_lt hk1_lt_pow, Nat.zero_mod]
        exact Nat.zero_le _
    have hndvd_k2 : ¬ p ∣ d.choose k₂ := by
      rw [not_dvd_choose_iff_digits_le]
      intro m
      let f : ℕ → ℕ := fun x =>
        if x = 0 then d % p - L - 1 else if x = j₀ then 1 else 0
      have hf_lt : ∀ x < len, f x < p := fun x _ => by
        dsimp [f]; split_ifs <;> omega
      have hk2_eq : k₂ = ∑ x ∈ Finset.range len, f x * p ^ x := by
        have h0_mem : 0 ∈ Finset.range len := Finset.mem_range.2 (by omega)
        have hj_mem : j₀ ∈ (Finset.range len).erase 0 :=
          Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hj₀_lt⟩
        rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hj_mem]
        have hrest0 : ∑ x ∈ ((Finset.range len).erase 0).erase j₀, f x * p ^ x = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hxj : x ≠ j₀ := Finset.ne_of_mem_erase hx
            have hx0 : x ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
            simp [f, hx0, hxj]
        rw [hrest0, add_zero]
        have hf0 : f 0 = d % p - L - 1 := by simp [f]
        have hfj : f j₀ = 1 := by
          have hne : j₀ ≠ 0 := by omega
          simp [f, hne]
        rw [hf0, hfj, pow_zero, mul_one, one_mul]
      rw [hk2_eq, sum_digits_div_pow_mod hp2 f hf_lt m]
      split_ifs with hm
      · dsimp [f]
        split_ifs with hm0 hmj
        · subst hm0; simp only [pow_zero, Nat.div_one]; omega
        · subst hmj; exact htop_pos
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hk2_lt_d : k₂ < d := by
      have hk2_le_d : k₂ ≤ d := by
        by_contra hgt
        push Not at hgt
        rw [Nat.choose_eq_zero_of_lt hgt] at hndvd_k2
        exact hndvd_k2 (dvd_zero p)
      by_contra heq
      have hk2_eq_d : k₂ = d := by omega
      have hd_mod_eq : k₂ % p = d % p := by rw [hk2_eq_d]
      have hk2_mod : k₂ % p = d % p - L - 1 := by
        have hp_dvd : p ∣ p ^ j₀ := dvd_pow_self p (by omega)
        obtain ⟨t, ht⟩ := hp_dvd
        dsimp [k₂]
        rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hk1_lt_d : k₁ < d := lt_trans hk1_lt_k2 hk2_lt_d
    -- Check (p - 1) ∣ (d - k₁) and (p - 1) ∣ (d - k₂)
    have hdvd1 : (p - 1) ∣ (d - k₁) := by
      have h1 : d ≡ digitSum p d [MOD (p - 1)] := modEq_digitSum hp2 d
      have h2 : digitSum p d = k₁ + (p - 1) := by omega
      rw [h2] at h1
      have h3 : k₁ + (p - 1) ≡ k₁ [MOD (p - 1)] := by
        rw [Nat.ModEq, Nat.add_mod_right]
      exact (Nat.modEq_iff_dvd' hk1_lt_d.le).1 (h1.trans h3).symm
    have hdvd2 : (p - 1) ∣ (d - k₂) := by
      have h1 : d - k₂ + (p ^ j₀ - 1) = d - k₁ := by
        have : 1 ≤ p ^ j₀ := Nat.one_le_pow _ _ hp_pos
        omega
      have hpow_dvd : (p - 1) ∣ (p ^ j₀ - 1) := by
        have h1' : p ≡ 1 [MOD (p - 1)] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
        have h2' := h1'.pow j₀
        rw [one_pow] at h2'
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp_pos)).1 h2'.symm
      exact (Nat.dvd_add_left hpow_dvd).1 (h1 ▸ hdvd1)
    let m₁ := (d - k₁) / (p - 1)
    let m₂ := (d - k₂) / (p - 1)
    have heq1 : d = k₁ + m₁ * (p - 1) := by
      have hmul : m₁ * (p - 1) = d - k₁ := Nat.div_mul_cancel hdvd1
      omega
    have heq2 : d = k₂ + m₂ * (p - 1) := by
      have hmul : m₂ * (p - 1) = d - k₂ := Nat.div_mul_cancel hdvd2
      omega
    have hm_le : m₂ ≤ m₁ := Nat.div_le_div_right (by omega)
    -- Show m₁ - m₂ = ∑ i ∈ range j₀, p ^ i ≡ 1 [MOD p], hence unit in ZMod (p ^ 2)
    have hgeom : (p - 1) * (∑ i ∈ Finset.range j₀, p ^ i) = p ^ j₀ - 1 := by
      induction j₀ with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp_pos
        have h2 : (p - 1) * p ^ n + p ^ n = p ^ (n + 1) := by
          calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
            _ = p * p ^ n := by rw [Nat.sub_add_cancel (by omega)]
            _ = p ^ (n + 1) := (pow_succ' p n).symm
        omega
    have hmdiff_eq : m₁ - m₂ = ∑ i ∈ Finset.range j₀, p ^ i := by
      have hmul : (m₁ - m₂) * (p - 1) = p ^ j₀ - 1 := by
        have h1 : (m₁ - m₂) * (p - 1) = m₁ * (p - 1) - m₂ * (p - 1) := Nat.sub_mul _ _ _
        have h2 : 1 ≤ p ^ j₀ := Nat.one_le_pow _ _ hp_pos
        omega
      have hmul2 : (p - 1) * (m₁ - m₂) = (p - 1) * (∑ i ∈ Finset.range j₀, p ^ i) := by
        rw [mul_comm, hmul, hgeom]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul2
    have hndvd_mdiff : ¬ p ∣ (m₁ - m₂) := by
      rw [hmdiff_eq]
      have hj₀_eq : j₀ = (j₀ - 1) + 1 := by omega
      rw [hj₀_eq, Finset.sum_range_succ', pow_zero]
      have hdvd_rest : p ∣ ∑ i ∈ Finset.range (j₀ - 1), p ^ (i + 1) := by
        refine Finset.dvd_sum fun i _ => ?_
        rw [pow_succ']
        exact dvd_mul_right p (p ^ i)
      intro hdiv
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hdvd_rest).1 hdiv)
    -- Apply the Fermat-quotient cancellation congruence to A, c!
    have hSk1 : ∑ a ∈ A, c a * a ^ k₁ = 0 :=
      zmod_sq_eq_zero_of_not_dvd_mul hndvd_k1 (hA.1 k₁ hk1_lt_d)
    have hSk2 : ∑ a ∈ A, c a * a ^ k₂ = 0 :=
      zmod_sq_eq_zero_of_not_dvd_mul hndvd_k2 (hA.1 k₂ hk2_lt_d)
    have hmul_γ : ((m₁ - m₂ : ℕ) : ZMod (p ^ 2)) * γ = 0 := by
      rw [← hA.2, Finset.mul_sum]
      calc ∑ a ∈ A, ((m₁ - m₂ : ℕ) : ZMod (p ^ 2)) * (c a * a ^ d)
          = ∑ a ∈ A, c a * (((m₁ - m₂ : ℕ) : ZMod (p ^ 2)) * a ^ d) :=
            Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a ∈ A, c a * ((m₁ : ZMod (p ^ 2)) * a ^ k₂ - (m₂ : ZMod (p ^ 2)) * a ^ k₁) :=
            Finset.sum_congr rfl fun a _ => by
              rw [zmod_sq_fermat_quotient_cancel hk1_ge2 hk2_ge2 hd hm_le heq1 heq2 a]
        _ = (m₁ : ZMod (p ^ 2)) * (∑ a ∈ A, c a * a ^ k₂) -
            (m₂ : ZMod (p ^ 2)) * (∑ a ∈ A, c a * a ^ k₁) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hSk2, hSk1]; ring
    exact zmod_sq_eq_zero_of_not_dvd_mul hndvd_mdiff hmul_γ

/-- **Part 4 (Main Theorem C) — Complete 3-Tier `ZMod (p ^ 2)` Kummer–Fermat-Quotient Dichotomy**:
For every prime `p` and every `d ≥ 2`, letting `H := digitSum p d - d % p`
(`= digitSum p (d / p)`, the sum of base-`p` digits of `⌊d / p⌋`, see
`digitSum_sub_mod_eq_digitSum_div`):
- **Tier 0 (`d < p`)**: a monic (`γ = 1`) shift-annihilator exists over `ZMod (p ^ 2)`.
- **Tier 1 (`p ≤ d`, `digitSum p d ≤ p`, `H ≤ p - 1`)**: no monic shift-annihilator exists,
  but a non-zero (`v_p(γ) = 1`, e.g. `γ = p`) shift-annihilator exists over `ZMod (p ^ 2)`.
- **Tier 2 (`p + 1 ≤ digitSum p d ∨ p ≤ H`)**: every shift-annihilator over `ZMod (p ^ 2)`
  forces `γ = 0` (total impossibility).
See `zmod_sq_shiftAnnihilator_trichotomy_iff` for the sharp bi-directional (`↔`) formulation
with unit exclusion and exact `γ = (p : ZMod (p ^ 2))` achievability across all `d : ℕ`. -/
theorem zmod_sq_shiftAnnihilator_trichotomy
    {p d : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d) :
    let H := digitSum p d - d % p
    (d < p → ∃ (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
      IsShiftAnnihilator d (1 : ZMod (p ^ 2)) A c) ∧
    (p ≤ d → digitSum p d ≤ p → H ≤ p - 1 →
      (¬ ∃ (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
        IsShiftAnnihilator d (1 : ZMod (p ^ 2)) A c) ∧
      (∃ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
        γ ≠ 0 ∧ IsShiftAnnihilator d γ A c)) ∧
    ((p + 1 ≤ digitSum p d ∨ p ≤ H) →
      ∀ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
        IsShiftAnnihilator d γ A c → γ = 0) := by
  have _ := hd
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_ne0 : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro h0
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 h0
    have hle := Nat.le_of_dvd hp_pos hdvd
    nlinarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact (exists_monic_shiftAnnihilator_zmod_pow_iff (p := p) (m := 2) le_rfl).2
  · intro hpd hsum_le hH_le
    refine ⟨?_, ?_⟩
    · intro hex
      have hlt := (exists_monic_shiftAnnihilator_zmod_pow_iff (p := p) (m := 2) le_rfl).1 hex
      omega
    · obtain ⟨A, c, hA⟩ := exists_shiftAnnihilator_zmod_sq_p_of_tier1 hsum_le hH_le
      exact ⟨(p : ZMod (p ^ 2)), A, c, hp_ne0, hA⟩
  · intro htier2 γ A c hA
    exact zmod_sq_shiftAnnihilator_eq_zero_of_tier2 htier2 hA

/-- **Part 4 (Main Theorem D — Sharp `↔` Companion to the 3-Tier `ZMod (p ^ 2)` Dichotomy)**:
For every prime `p` and every `d : ℕ`, letting `H := digitSum p d - d % p`
(`= digitSum p (d / p) = s_p(⌊d / p⌋)`, see `digitSum_sub_mod_eq_digitSum_div`), the
achievable shift-annihilator targets over `ZMod (p ^ 2)` partition all degrees into three
sharp, mutually exclusive and exhaustive regimes:
- **Tier 0 (`↔`):** a monic (`γ = 1`) shift-annihilator exists iff a unit-target (`IsUnit γ`)
  shift-annihilator exists iff `d < p`.
- **Tier 1 (`↔`):** no unit target exists AND the exact target `γ = (p : ZMod (p ^ 2))` is
  achievable iff `p ≤ d ∧ digitSum p d ≤ p ∧ H ≤ p - 1`.
- **Tier 2 (`↔`):** every shift-annihilator forces `γ = 0` iff `p + 1 ≤ digitSum p d ∨ p ≤ H`. -/
theorem zmod_sq_shiftAnnihilator_trichotomy_iff
    {p d : ℕ} [hp : Fact p.Prime] :
    let H := digitSum p d - d % p
    ((∃ (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
        IsShiftAnnihilator d (1 : ZMod (p ^ 2)) A c) ↔ d < p) ∧
    ((∃ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
        IsUnit γ ∧ IsShiftAnnihilator d γ A c) ↔ d < p) ∧
    (((∀ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
          IsShiftAnnihilator d γ A c → ¬ IsUnit γ) ∧
      (∃ (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
          IsShiftAnnihilator d (p : ZMod (p ^ 2)) A c)) ↔
      (p ≤ d ∧ digitSum p d ≤ p ∧ H ≤ p - 1)) ∧
    ((∀ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
        IsShiftAnnihilator d γ A c → γ = 0) ↔
      (p + 1 ≤ digitSum p d ∨ p ≤ H)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_ne0 : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro h0
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 h0
    have hle := Nat.le_of_dvd hp_pos hdvd
    nlinarith
  have h0a : (∃ (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
      IsShiftAnnihilator d (1 : ZMod (p ^ 2)) A c) ↔ d < p :=
    exists_monic_shiftAnnihilator_zmod_pow_iff (p := p) (m := 2) le_rfl
  have h0b : (∃ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (c : ZMod (p ^ 2) → ZMod (p ^ 2)),
      IsUnit γ ∧ IsShiftAnnihilator d γ A c) ↔ d < p := by
    constructor
    · rintro ⟨γ, A, c, ⟨u, rfl⟩, hA⟩
      have hsc := hA.scale_weights ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))
      have h1 : ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) = 1 :=
        Units.inv_mul u
      rw [h1] at hsc
      exact h0a.1 ⟨A, _, hsc⟩
    · intro hdp
      obtain ⟨A, c, hA⟩ := h0a.2 hdp
      exact ⟨1, A, c, isUnit_one, hA⟩
  dsimp only
  refine ⟨h0a, h0b, ?_, ?_⟩
  · constructor
    · rintro ⟨hno_unit, ⟨A, c, hpA⟩⟩
      have hpd : p ≤ d := by
        by_contra hlt
        push Not at hlt
        obtain ⟨γ, A', c', hu, hA'⟩ := h0b.2 hlt
        exact hno_unit γ A' c' hA' hu
      have hnot_t2 : ¬ (p + 1 ≤ digitSum p d ∨ p ≤ digitSum p d - d % p) := fun ht2 =>
        hp_ne0 (zmod_sq_shiftAnnihilator_eq_zero_of_tier2 ht2 hpA)
      exact ⟨hpd, by omega, by omega⟩
    · rintro ⟨hpd, hsum_le, hH_le⟩
      refine ⟨fun γ A c hA hu => ?_, exists_shiftAnnihilator_zmod_sq_p_of_tier1 hsum_le hH_le⟩
      have hlt := h0b.1 ⟨γ, A, c, hu, hA⟩
      omega
  · constructor
    · intro hall0
      by_contra hnot
      have hsum_le : digitSum p d ≤ p := by omega
      have hH_le : digitSum p d - d % p ≤ p - 1 := by omega
      obtain ⟨A, c, hpA⟩ := exists_shiftAnnihilator_zmod_sq_p_of_tier1 hsum_le hH_le
      exact hp_ne0 (hall0 (p : ZMod (p ^ 2)) A c hpA)
    · intro ht2 γ A c hA
      exact zmod_sq_shiftAnnihilator_eq_zero_of_tier2 ht2 hA

end MathDiscovery.FrobeniusShiftAnnihilator
