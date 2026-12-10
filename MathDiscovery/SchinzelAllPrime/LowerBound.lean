import MathDiscovery.SchinzelAllPrime.ProjectivePlane
import MathDiscovery.SchinzelAllPrime.MixedCarry
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# All-Prime Non-Split Lower Bound for Schinzel's Conjecture (`p ≥ 2`, `r ≥ 3`)

This module constructs, uniformly for EVERY prime `p ≥ 2` and EVERY rank `r ≥ 3`, a genuinely
primitive integral homogeneous polynomial `F : MvPolynomial (Fin r) ℤ` of degree
`d_p = p (p² + p + 1)` such that

```lean
∀ x : Fin r → ℤ, (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval x F
```

## Proof Architecture
1. **Elementary arithmetic**: 10-line self-contained proofs of Lucas's congruence
   `(u.choose (i₀ + p * i₁) : ZMod p) = (u % p).choose i₀ * (u / p).choose i₁` (via
   `(1 + X)^p = 1 + X^p` in `Polynomial (ZMod p)`) and `n! = p^(n / p) * f` with `¬ p ∣ f`
   for `n < p²`.
2. **Bad-point-centered base form `F0`**: Using `P2.exists_matching_partition`, sum over the
   `p + 1` edge-disjoint perfect matchings of `PG(2, p)` the product of degree-`p` forms
   `Q_{L, P_*} = (L·x)^p - p^{p-1} (L·x)(M·x)^{p-1} - p^p c_{L,P_*} G_{L,P_*}(x)`.
   Then `F0 ≡ ∏_L (L·x)^p ≠ 0 (mod p)`, `p^{p² + 2p} ∣ F0(x)` everywhere, and at every point
   `P ∈ PG(2, p)` its mod-`p` defect on `x_chart(P, u₁, u₂)` lies in `allowedMahlerSubmodule p`.
3. **Universal separator `U_P^*` & delta-function patches `D^*_{P, idx}`**:
   One degree-`p³` separator per point `P`, with a 2-line off-chart valuation proof
   (`p^{(p+1)²} ∣ D^*_{P, idx}(x)` for all `R ≠ P`), exact on-chart Lucas match, and
   `E_{idx} ≥ p + 1 ≥ 1` so `F = F0 - ∑_P ∑_{idx} γ_{P, idx} D^*_{P, idx} ≡ F0 ≢ 0 (mod p)`.
4. **Content division & rank lifting**: Dividing out the prime-to-`p` coefficient GCD yields a
   genuinely primitive ternary form, and `MvPolynomial.rename (Fin.castLE hr)` lifts it to all
   ranks `r ≥ 3`.
-/

namespace MathDiscovery.SchinzelAllPrime

open Finset MvPolynomial

section ElementaryArithmetic

variable {p : ℕ} [hp : Fact p.Prime]

/-- Self-contained 2-digit Legendre factorization: for `n < p²`, `n ! = p ^ (n / p) * f`
for some `f : ℕ` not divisible by `p`. -/
lemma factorial_eq_pow_mul_coprime {n : ℕ} (hn : n < p ^ 2) :
    ∃ f : ℕ, ¬ p ∣ f ∧ n.factorial = p ^ (n / p) * f := by
  induction n with
  | zero =>
    exact ⟨1, hp.out.not_dvd_one, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf, hfac⟩ := ih (by omega)
    by_cases hdvd : p ∣ n + 1
    · obtain ⟨q, hq⟩ := hdvd
      have hq_lt : q < p := by
        have : p * q < p * p := by rw [← hq, ← sq]; exact hn
        exact (Nat.mul_lt_mul_left hp.out.pos).mp this
      have hq_pos : 0 < q := by
        rcases q with _ | q
        · simp at hq
        · omega
      have hq_ndvd : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq_pos hq_lt
      have hdiv : (n + 1) / p = n / p + 1 := by
        have h1 : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.out.pos]
        have h2 : n / p = q - 1 := by
          have : n = p * (q - 1) + (p - 1) := by
            have hp1 : 1 ≤ p := hp.out.one_le
            zify [hp1, show 1 ≤ q by omega] at hq ⊢; nlinarith
          rw [this, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (by have := hp.out.pos; omega),
            add_zero]
        omega
      refine ⟨q * f, fun h => (hp.out.dvd_mul.mp h).elim hq_ndvd hf, ?_⟩
      rw [Nat.factorial_succ, hfac, hdiv, hq, pow_succ]
      ring
    · have hdiv : (n + 1) / p = n / p := by
        have hrem : (n + 1) % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have hmod : n % p + 1 < p := by
          have h1 := Nat.div_add_mod n p
          have h2 := Nat.mod_lt n hp.out.pos
          by_contra hge
          have heq : n % p = p - 1 := by omega
          have : n + 1 = p * (n / p + 1) := by rw [mul_add, mul_one]; omega
          exact hdvd ⟨n / p + 1, this⟩
        have hsplit : n + 1 = p * (n / p) + (n % p + 1) := by
          have := Nat.div_add_mod n p; omega
        rw [hsplit, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt hmod, add_zero]
      refine ⟨(n + 1) * f, fun h => (hp.out.dvd_mul.mp h).elim hdvd hf, ?_⟩
      rw [Nat.factorial_succ, hfac, hdiv]
      ring

/-- Self-contained Lucas congruence in `ZMod p`: for `i₀ < p` and any `u, i₁ : ℕ`,
`(u.choose (i₀ + p * i₁) : ZMod p) = ((u % p).choose i₀ : ZMod p) * ((u / p).choose i₁ : ZMod p)`. -/
lemma choose_cast_zmod_lucas (u i₀ i₁ : ℕ) (hi₀ : i₀ < p) :
    ((u.choose (i₀ + p * i₁) : ℕ) : ZMod p) =
      ((u % p).choose i₀ : ZMod p) * ((u / p).choose i₁ : ZMod p) := by
  -- Helper: `(∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n`.
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)) (n : ℕ),
      (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
    intro s f n
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  -- Compare the coefficient of `X ^ (i₀ + p * i₁)` in `(1 + X)^u = (1 + X)^(u % p) * (1 + X^p)^(u / p)`!
  have hpoly : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ u) =
      ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (u % p)) *
      ((1 + Polynomial.X ^ p : Polynomial (ZMod p)) ^ (u / p)) := by
    conv_lhs => rw [← Nat.mod_add_div u p]
    rw [pow_add, pow_mul]
    rw [add_pow_char (1 : Polynomial (ZMod p)) Polynomial.X p, one_pow]
  -- Expand `(1 + X)^m` and `(1 + X^p)^m` explicitly.
  have h1 : ∀ m : ℕ, (1 + Polynomial.X : Polynomial (ZMod p)) ^ m =
      ∑ a ∈ Finset.range (m + 1), Polynomial.C ((m.choose a : ℕ) : ZMod p) * Polynomial.X ^ a := by
    intro m; rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [one_pow, mul_one, mul_comm, ← map_natCast Polynomial.C]
  have h2 : ∀ m : ℕ, (1 + Polynomial.X ^ p : Polynomial (ZMod p)) ^ m =
      ∑ b ∈ Finset.range (m + 1), Polynomial.C ((m.choose b : ℕ) : ZMod p) * Polynomial.X ^ (p * b) := by
    intro m; rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ _), ← map_natCast Polynomial.C]
  -- LHS coeff is `(u.choose (i₀ + p * i₁) : ZMod p)`.
  have hlhs : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ u).coeff (i₀ + p * i₁) =
      (u.choose (i₀ + p * i₁) : ZMod p) := by
    rw [h1 u, hsum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hle : i₀ + p * i₁ ≤ u
    · rw [Finset.sum_eq_single (i₀ + p * i₁)]
      · simp
      · intro k _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hklt : k < u + 1 := Finset.mem_range.mp hk
      simp [show i₀ + p * i₁ ≠ k by omega]
  have hrhs : (((∑ a ∈ Finset.range (u % p + 1),
        Polynomial.C (((u % p).choose a : ℕ) : ZMod p) * Polynomial.X ^ a) *
      (∑ b ∈ Finset.range (u / p + 1),
        Polynomial.C (((u / p).choose b : ℕ) : ZMod p) * Polynomial.X ^ (p * b))).coeff (i₀ + p * i₁)) =
      ((u % p).choose i₀ : ZMod p) * ((u / p).choose i₁ : ZMod p) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrew : ∀ a b : ℕ,
        Polynomial.C (((u % p).choose a : ℕ) : ZMod p) * Polynomial.X ^ a *
          (Polynomial.C (((u / p).choose b : ℕ) : ZMod p) * Polynomial.X ^ (p * b)) =
        Polynomial.C ((((u % p).choose a : ℕ) : ZMod p) * (((u / p).choose b : ℕ) : ZMod p)) *
          Polynomial.X ^ (a + p * b) := by
      intro a b; rw [map_mul, pow_add]; ring
    simp_rw [hrew, hsum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hmod_lt : u % p < p := Nat.mod_lt u hp.out.pos
    by_cases h1le : i₀ ≤ u % p
    · rw [Finset.sum_eq_single i₀]
      · by_cases h2le : i₁ ≤ u / p
        · rw [Finset.sum_eq_single i₁]
          · simp
          · intro b _ hne
            have hneq : i₀ + p * b ≠ i₀ + p * i₁ := by
              intro heq
              have : p * b = p * i₁ := by omega
              exact hne (Nat.eq_of_mul_eq_mul_left hp.out.pos this)
            simp only [hneq.symm, ↓reduceIte, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := u / p) (k := i₁) (by omega), Nat.cast_zero, mul_zero]
          refine Finset.sum_eq_zero (fun b hb => ?_)
          have hblt : b < u / p + 1 := Finset.mem_range.mp hb
          have hneq : i₀ + p * b ≠ i₀ + p * i₁ := by
            intro heq
            have : p * b = p * i₁ := by omega
            have : b = i₁ := Nat.eq_of_mul_eq_mul_left hp.out.pos this
            omega
          simp only [hneq.symm, ↓reduceIte, mul_zero]
      · intro a ha hne
        refine Finset.sum_eq_zero (fun b _ => ?_)
        have halt : a < p := by have := Finset.mem_range.mp ha; omega
        have hneq : a + p * b ≠ i₀ + p * i₁ := by
          intro heq
          have hmod := congrArg (· % p) heq
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hi₀, Nat.mod_eq_of_lt halt] at hmod
          exact hne hmod
        simp only [hneq.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (n := u % p) (k := i₀) (by omega), Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b _ => ?_))
      have halt : a < u % p + 1 := Finset.mem_range.mp ha
      have hap : a < p := by omega
      have hneq : a + p * b ≠ i₀ + p * i₁ := by
        intro heq
        have hmod := congrArg (· % p) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hi₀, Nat.mod_eq_of_lt hap] at hmod
        omega
      simp only [hneq.symm, ↓reduceIte, mul_zero]
  have hfinal := congrArg (fun P => P.coeff (i₀ + p * i₁)) hpoly
  rw [hlhs, h1 (u % p), h2 (u / p), hrhs] at hfinal
  exact hfinal

/-- 2-digit Lucas specialization: for `i₀ < p` and `i₁ < p`,
`((u.choose (i₀ + p * i₁) : ℕ) : ZMod p) = ((u % p).choose i₀ : ZMod p) * (((u / p) % p).choose i₁ : ZMod p)`. -/
lemma choose_cast_zmod_two_digits (u i₀ i₁ : ℕ) (hi₀ : i₀ < p) (hi₁ : i₁ < p) :
    ((u.choose (i₀ + p * i₁) : ℕ) : ZMod p) =
      ((u % p).choose i₀ : ZMod p) * (((u / p) % p).choose i₁ : ZMod p) := by
  rw [choose_cast_zmod_lucas u i₀ i₁ hi₀]
  have h2 := choose_cast_zmod_lucas (p := p) (u / p) i₁ 0 hi₁
  simp only [mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h2
  rw [h2]

/-- Integer Fermat quotient `fermatQ p n = (n ^ p - n) / p`. -/
def fermatQ (p : ℕ) (n : ℤ) : ℤ := (n ^ p - n) / (p : ℤ)

lemma mul_fermatQ (n : ℤ) : (p : ℤ) * fermatQ p n = n ^ p - n := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [ZMod.pow_card]

/-- Basic `p`-adic divisibility for `a^p - p^(p-1) a b^(p-1)`:
(1) If `p ∣ a`, then `p^p ∣ a^p - p^(p-1) a b^(p-1)`. -/
lemma dvd_pow_p_Q {a b : ℤ} (ha : (p : ℤ) ∣ a) :
    (p : ℤ) ^ p ∣ a ^ p - (p : ℤ) ^ (p - 1) * a * b ^ (p - 1) := by
  obtain ⟨A, rfl⟩ := ha
  have hp1 : 1 ≤ p := hp.out.one_le
  refine ⟨A ^ p - A * b ^ (p - 1), ?_⟩
  rw [mul_pow]
  have hpow : (p : ℤ) ^ (p - 1) * (p : ℤ) = (p : ℤ) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp1]
  linear_combination -(A * b ^ (p - 1)) * hpow

/-- (2) If `p ∣ a` and `¬ p ∣ b`, then `p^(p + 1) ∣ a^p - p^(p-1) a b^(p-1)`. -/
lemma dvd_pow_p_succ_Q {a b : ℤ} (ha : (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (p : ℤ) ^ (p + 1) ∣ a ^ p - (p : ℤ) ^ (p - 1) * a * b ^ (p - 1) := by
  obtain ⟨A, rfl⟩ := ha
  have hp1 : 1 ≤ p := hp.out.one_le
  have hfac : ((p : ℤ) * A) ^ p - (p : ℤ) ^ (p - 1) * ((p : ℤ) * A) * b ^ (p - 1) =
      (p : ℤ) ^ p * (A ^ p - A * b ^ (p - 1)) := by
    rw [mul_pow]
    have hpow : (p : ℤ) ^ (p - 1) * (p : ℤ) = (p : ℤ) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    linear_combination -(A * b ^ (p - 1)) * hpow
  rw [hfac, pow_succ]
  apply mul_dvd_mul_left
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hb_ne : (b : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hb_ne, mul_one, sub_self]

/-- (3) If `p ∣ a` and `p ∣ b`, then `p^(p + 1) ∣ p^(p - 1) * a * b^(p - 1)`. -/
lemma dvd_pow_p_succ_second_term {a b : ℤ} (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    (p : ℤ) ^ (p + 1) ∣ (p : ℤ) ^ (p - 1) * a * b ^ (p - 1) := by
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpow : (p : ℤ) ^ (p - 1) * ((p : ℤ) * A) * ((p : ℤ) * B) ^ (p - 1) =
      (p : ℤ) ^ (2 * p - 1) * (A * B ^ (p - 1)) := by
    rw [mul_pow]
    have he : (p : ℤ) ^ (p - 1) * (p : ℤ) * (p : ℤ) ^ (p - 1) = (p : ℤ) ^ (2 * p - 1) := by
      rw [← pow_succ, ← pow_add, show p - 1 + 1 + (p - 1) = 2 * p - 1 by omega]
    linear_combination (A * B ^ (p - 1)) * he
  rw [hpow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : p + 1 ≤ 2 * p - 1)) _

/-- Exact `(p + 1)`-level expansion of `((p * X)^p - p^(p-1) * (p * X) * b^(p-1)) / p^(p+1) mod p`
when `X = c + a₁ * R₁ + a₂ * R₂ + p * V_tot`, `b = m₀ + p * m₁ + p^2 * m₂`, `¬ p ∣ m₀`! -/
lemma good_factor_div_mod_p
    {c a₁ a₂ R₁ R₂ V_tot m₀ m₁ m₂ : ℤ} (hm₀ : ¬ (p : ℤ) ∣ m₀) :
    let X : ℤ := c + a₁ * R₁ + a₂ * R₂ + p * V_tot
    let b : ℤ := m₀ + p * m₁ + p ^ 2 * m₂
    let L₀ : ℤ := a₁ * R₁ + a₂ * R₂
    let X₀ : ℤ := c + L₀
    let q₀ : ℤ := (m₀ ^ (p - 1) - 1) / p
    let q_good : ℤ :=
      -V_tot +
      a₁ ^ p * fermatQ p R₁ + a₂ ^ p * fermatQ p R₂ +
      fermatQ p c + fermatQ p a₁ * R₁ + fermatQ p a₂ * R₂ +
      (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * c ^ (p - h) * L₀ ^ h) +
      (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * (a₁ * R₁) ^ h * (a₂ * R₂) ^ (p - h)) -
      X₀ * (q₀ + ((p - 1 : ℕ) : ℤ) * m₀ ^ (p - 2) * m₁)
    (p : ℤ) ^ (p + 2) ∣
      (((p : ℤ) * X) ^ p - (p : ℤ) ^ (p - 1) * ((p : ℤ) * X) * b ^ (p - 1)) -
        (p : ℤ) ^ (p + 1) * q_good := by
  intro X b L₀ X₀ q₀ q_good
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : 1 ≤ p := hp.out.one_le
  -- Factor out `p^p`, leaving `p^2 ∣ (X^p - X * b^(p - 1)) - p * q_good`.
  have hfac : (((p : ℤ) * X) ^ p - (p : ℤ) ^ (p - 1) * ((p : ℤ) * X) * b ^ (p - 1)) -
      (p : ℤ) ^ (p + 1) * q_good =
      (p : ℤ) ^ p * ((X ^ p - X * b ^ (p - 1)) - (p : ℤ) * q_good) := by
    rw [mul_pow, pow_succ]
    have hpow : (p : ℤ) ^ (p - 1) * (p : ℤ) = (p : ℤ) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    linear_combination -(X * b ^ (p - 1)) * hpow
  rw [hfac, show p + 2 = p + 2 from rfl, pow_add]
  apply mul_dvd_mul_left
  -- Part A: `p^2 ∣ X^p - X₀^p`.
  have hXp : (p : ℤ) ^ 2 ∣ X ^ p - X₀ ^ p := by
    have hexp : X ^ p = ((p : ℤ) * V_tot + X₀) ^ p := by dsimp only [X, X₀, L₀]; ring
    rw [hexp, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine Finset.dvd_sum (fun k _ => ?_)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, pow_one, Nat.choose_one_right]
      exact ⟨V_tot * X₀ ^ (p - 1), by ring⟩
    · have hge2 : 2 ≤ k + 1 := by omega
      rw [mul_pow]
      have hd : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (k + 1) := pow_dvd_pow (p : ℤ) hge2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
  -- Part B: `p^2 ∣ b^(p - 1) - (1 + p * (q₀ + (p - 1) * m₀^(p - 2) * m₁))`.
  have hq₀ : (p : ℤ) * q₀ = m₀ ^ (p - 1) - 1 := by
    apply Int.mul_ediv_cancel'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hm₀_ne : (m₀ : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [ZMod.pow_card_sub_one_eq_one hm₀_ne, sub_self]
  have hbp : (p : ℤ) ^ 2 ∣ b ^ (p - 1) - (1 + (p : ℤ) * (q₀ + ((p - 1 : ℕ) : ℤ) * m₀ ^ (p - 2) * m₁)) := by
    have hb_eq : b = (p : ℤ) * (m₁ + (p : ℤ) * m₂) + m₀ := by dsimp only [b]; ring
    rw [hb_eq, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rcases hp_case : p - 1 with _ | n
    · omega
    · rw [Finset.sum_range_succ']
      simp only [zero_add, pow_one, Nat.choose_one_right]
      rw [add_assoc, add_sub_assoc]
      refine dvd_add ?_ ?_
      · refine Finset.dvd_sum (fun k _ => ?_)
        rw [mul_pow]
        have hd : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (k + 1 + 1) := pow_dvd_pow (p : ℤ) (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
      · have hn1 : n + 1 = p - 1 := hp_case.symm
        have hn0 : n + 1 - 1 = p - 2 := by omega
        rw [hn0, hn1]
        refine ⟨m₂ * m₀ ^ (p - 2) * ((p - 1 : ℕ) : ℤ), ?_⟩
        linear_combination -hq₀
  -- Part C: Exact identity in `ℤ` for `X₀^p - X₀ = p * q_X₀`!
  have hX₀_id : X₀ ^ p - X₀ =
      (p : ℤ) * (a₁ ^ p * fermatQ p R₁ + a₂ ^ p * fermatQ p R₂ +
        fermatQ p c + fermatQ p a₁ * R₁ + fermatQ p a₂ * R₂ +
        (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * c ^ (p - h) * L₀ ^ h) +
        (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * (a₁ * R₁) ^ h * (a₂ * R₂) ^ (p - h))) := by
    have hbin_Ioo : ∀ u v : ℤ,
        (u + v) ^ p = u ^ p + v ^ p +
          (p : ℤ) * ∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * u ^ h * v ^ (p - h) := by
      intro u v
      rw [add_pow, Finset.sum_range_succ]
      simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hreidx : (∑ k ∈ Finset.range (p - 1), u ^ (k + 1) * v ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) =
          (p : ℤ) * ∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * u ^ h * v ^ (p - h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Ioo.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro h hh
          obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hh
          exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hklt : k < p - 1 := Finset.mem_range.mp hk
          have hdvd : p ∣ p.choose (k + 1) := Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
          have hch : (p.choose (k + 1) : ℤ) = (p : ℤ) * ((p.choose (k + 1) / p : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
          rw [hch]; ring
      have hsplit_p : (∑ k ∈ Finset.range p, u ^ k * v ^ (p - k) * (p.choose k : ℤ)) =
          (∑ k ∈ Finset.range (p - 1), u ^ (k + 1) * v ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) +
          v ^ p := by
        have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
        rw [hrange, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [hsplit_p, hreidx]; ring
    have h1 := hbin_Ioo L₀ c
    have h2 := hbin_Ioo (a₁ * R₁) (a₂ * R₂)
    have hX₀_def : X₀ = L₀ + c := by dsimp only [X₀]; ring
    have hL₀_def : L₀ = a₁ * R₁ + a₂ * R₂ := rfl
    have hfc := mul_fermatQ (p := p) c
    have hfa1 := mul_fermatQ (p := p) a₁
    have hfa2 := mul_fermatQ (p := p) a₂
    have hfr1 := mul_fermatQ (p := p) R₁
    have hfr2 := mul_fermatQ (p := p) R₂
    have hsum_c : (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * L₀ ^ h * c ^ (p - h)) =
        ∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * c ^ (p - h) * L₀ ^ h :=
      Finset.sum_congr rfl (fun h _ => by ring)
    rw [hsum_c] at h1
    rw [hX₀_def, h1, hL₀_def, h2, mul_pow, mul_pow]
    linear_combination -hfc - a₁ ^ p * hfr1 - a₂ ^ p * hfr2 - R₁ * hfa1 - R₂ * hfa2
  -- Combine Parts A, B, C modulo `p^2`!
  let δ := b ^ (p - 1) - (1 + (p : ℤ) * (q₀ + ((p - 1 : ℕ) : ℤ) * m₀ ^ (p - 2) * m₁))
  have hcomb : (X ^ p - X * b ^ (p - 1)) - (p : ℤ) * q_good =
      (X ^ p - X₀ ^ p) - X * δ - (p : ℤ) ^ 2 * (V_tot * (q₀ + ((p - 1 : ℕ) : ℤ) * m₀ ^ (p - 2) * m₁)) := by
    dsimp only [δ, X, q_good]
    linear_combination hX₀_id
  rw [hcomb]
  refine dvd_sub (dvd_sub hXp (dvd_mul_of_dvd_right hbp X)) (dvd_mul_right _ _)

end ElementaryArithmetic

section Construction

variable {p : ℕ} [hp : Fact p.Prime]

/-- Linear form in 3 variables over `ℤ`. -/
noncomputable def linForm (v : Fin 3 → ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ i : Fin 3, MvPolynomial.C (v i) * MvPolynomial.X i

/-- Linear form in 3 variables over `ZMod p`. -/
noncomputable def linFormZMod (v : Fin 3 → ZMod p) : MvPolynomial (Fin 3) (ZMod p) :=
  ∑ i : Fin 3, MvPolynomial.C (v i) * MvPolynomial.X i

lemma eval_linForm (v x : Fin 3 → ℤ) :
    MvPolynomial.eval x (linForm v) = dot3 v x := by
  simp [linForm, dot3, Fin.sum_univ_three]

lemma isHomogeneous_linForm (v : Fin 3 → ℤ) :
    (linForm v).IsHomogeneous 1 := by
  unfold linForm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (v i)).mul (MvPolynomial.isHomogeneous_X ℤ i)

lemma map_linForm (v : Fin 3 → ℤ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (linForm v) =
      linFormZMod (fun i => (v i : ZMod p)) := by
  simp [linForm, linFormZMod, map_sum, map_mul, MvPolynomial.map_X]

lemma linFormZMod_ne_zero {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    linFormZMod v ≠ 0 := by
  have hex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  intro h0
  have hc := congrArg (fun f : MvPolynomial (Fin 3) (ZMod p) => f.coeff (Finsupp.single i 1)) h0
  simp only [linFormZMod, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X] at hc
  rw [Finset.sum_eq_single i] at hc
  · simp only [↓reduceIte, mul_one] at hc; exact hi hc
  · intro j _ hji
    have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
      intro h; exact hji ((Finsupp.single_left_inj (one_ne_zero)).mp h)
    simp [hne]
  · simp

/-- Homogeneity of a finite product of degree-`k` homogeneous polynomials. -/
lemma isHomogeneous_prod_const {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℤ)
    (k : ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous k) :
    (∏ i ∈ s, f i).IsHomogeneous (s.card * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) ℤ
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Normalized local chart point `x_chart(P, u₁, u₂) = P.intVec + (p * u₁) • e1 + (p * u₂) • e2`. -/
def xChart (P : P2 p) (u₁ u₂ : ℕ) : Fin 3 → ℤ :=
  P.intVec + ((p : ℤ) * (u₁ : ℤ)) • (P.chart).e1 + ((p : ℤ) * (u₂ : ℤ)) • (P.chart).e2

lemma dot3_y0_xChart (P : P2 p) (u₁ u₂ : ℕ) :
    dot3 (P.chart).y0 (xChart P u₁ u₂) = 1 := by
  simp only [xChart, dot3_add_right, dot3_smul_right,
    (P.chart).dot_y0_P, (P.chart).dot_y0_e1, (P.chart).dot_y0_e2]
  ring

lemma dot3_y1_xChart (P : P2 p) (u₁ u₂ : ℕ) :
    dot3 (P.chart).y1 (xChart P u₁ u₂) = (p : ℤ) * (u₁ : ℤ) := by
  simp only [xChart, dot3_add_right, dot3_smul_right,
    (P.chart).dot_y1_P, (P.chart).dot_y1_e1, (P.chart).dot_y1_e2]
  ring

lemma dot3_y2_xChart (P : P2 p) (u₁ u₂ : ℕ) :
    dot3 (P.chart).y2 (xChart P u₁ u₂) = (p : ℤ) * (u₂ : ℤ) := by
  simp only [xChart, dot3_add_right, dot3_smul_right,
    (P.chart).dot_y2_P, (P.chart).dot_y2_e1, (P.chart).dot_y2_e2]
  ring

/-- Congruence of `eval x F` modulo `m` when `x ≡ y (mod m)` coordinatewise. -/
lemma eval_sub_dvd_of_coord_dvd {m : ℤ} {x y : Fin 3 → ℤ}
    (hxy : ∀ i : Fin 3, m ∣ x i - y i) (F : MvPolynomial (Fin 3) ℤ) :
    m ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [map_add]
    have : MvPolynomial.eval x f + MvPolynomial.eval x g -
        (MvPolynomial.eval y f + MvPolynomial.eval y g) =
        (MvPolynomial.eval x f - MvPolynomial.eval y f) +
        (MvPolynomial.eval x g - MvPolynomial.eval y g) := by ring
    rw [this]; exact dvd_add hf hg
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.eval_X]
    have : MvPolynomial.eval x f * x i - MvPolynomial.eval y f * y i =
        (MvPolynomial.eval x f - MvPolynomial.eval y f) * x i +
        MvPolynomial.eval y f * (x i - y i) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (hxy i) _)

/-- Homogeneity reduction: for a homogeneous form `F` of degree `d = p * (p² + p + 1)`,
`(p : ℤ) ^ ((p + 1) ^ 2) ∣ eval x F` holds for ALL `x : Fin 3 → ℤ` if and only if
it holds on all normalized local chart points `xChart P u₁ u₂` (`P : P2 p`, `u₁, u₂ : ℕ`). -/
lemma dvd_all_of_dvd_xChart {F : MvPolynomial (Fin 3) ℤ}
    (hdeg : F.IsHomogeneous (p * (p ^ 2 + p + 1)))
    (hchart : ∀ (P : P2 p) (u₁ u₂ : ℕ), (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval (xChart P u₁ u₂) F) :
    ∀ x : Fin 3 → ℤ, (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval x F := by
  intro x
  have hp2 : 2 ≤ p := hp.out.two_le
  let K := (p + 1) ^ 2
  let xmod : Fin 3 → ZMod p := fun i => (x i : ZMod p)
  by_cases hx0 : xmod = 0
  · -- All coordinates of `x` are divisible by `p`: `eval (p • x') F = p^d * eval x' F` and `d ≥ K`!
    have hdvd : ∀ i, (p : ℤ) ∣ x i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx0 i)
    let x' : Fin 3 → ℤ := fun i => x i / (p : ℤ)
    have hx_eq : x = (p : ℤ) • x' := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, x']; exact (Int.mul_ediv_cancel' (hdvd i)).symm
    rw [hx_eq, hdeg.eval_smul]
    have hK_le : K ≤ p * (p ^ 2 + p + 1) := by dsimp only [K]; nlinarith
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hK_le) _
  · -- Nonzero mod `p`: let `P = P2.ofVec xmod`, normalize `dot3 y0 x` to `1 mod p^K`!
    let P := P2.ofVec xmod
    let s₀ : ℤ := dot3 (P.chart).y0 x
    let s₁ : ℤ := dot3 (P.chart).y1 x
    let s₂ : ℤ := dot3 (P.chart).y2 x
    have hs₀_ndvd : ¬ (p : ℤ) ∣ s₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdot : (s₀ : ZMod p) = dot3 (fun i => ((P.chart).y0 i : ZMod p)) xmod := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) (P.chart).y0 x).symm
        simpa only [Int.coe_castRingHom, s₀, xmod] using h
      rw [hdot, ← P2.leadScalar_smul_ofVec hx0, dot3_smul_right]
      have h1 : dot3 (fun i => ((P.chart).y0 i : ZMod p)) P.vec = 1 := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) (P.chart).y0 P.intVec).symm
        rw [(P.chart).dot_y0_P] at h
        simpa only [Int.coe_castRingHom, P2.intVec_cast, Int.cast_one] using h.symm
      rw [h1, mul_one]
      exact P2.leadScalar_ne_zero hx0
    have hs₁_dvd : (p : ℤ) ∣ s₁ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdot : (s₁ : ZMod p) = dot3 (fun i => ((P.chart).y1 i : ZMod p)) xmod := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) (P.chart).y1 x).symm
        simpa only [Int.coe_castRingHom, s₁, xmod] using h
      rw [hdot, ← P2.leadScalar_smul_ofVec hx0, dot3_smul_right]
      have h0 : dot3 (fun i => ((P.chart).y1 i : ZMod p)) P.vec = 0 := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) (P.chart).y1 P.intVec).symm
        rw [(P.chart).dot_y1_P] at h
        simpa only [Int.coe_castRingHom, P2.intVec_cast, Int.cast_zero] using h.symm
      rw [h0, mul_zero]
    have hs₂_dvd : (p : ℤ) ∣ s₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdot : (s₂ : ZMod p) = dot3 (fun i => ((P.chart).y2 i : ZMod p)) xmod := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) (P.chart).y2 x).symm
        simpa only [Int.coe_castRingHom, s₂, xmod] using h
      rw [hdot, ← P2.leadScalar_smul_ofVec hx0, dot3_smul_right]
      have h0 : dot3 (fun i => ((P.chart).y2 i : ZMod p)) P.vec = 0 := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) (P.chart).y2 P.intVec).symm
        rw [(P.chart).dot_y2_P] at h
        simpa only [Int.coe_castRingHom, P2.intVec_cast, Int.cast_zero] using h.symm
      rw [h0, mul_zero]
    -- Invert `s₀` modulo `p ^ K` via Bézout (`IsCoprime`)!
    have hcop : IsCoprime s₀ ((p : ℤ) ^ K) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      exact (hp_int.coprime_iff_not_dvd.mpr hs₀_ndvd).symm.pow_right
    obtain ⟨t, q, htq⟩ := hcop
    -- `t * s₀ + q * p^K = 1`, so `¬ p ∣ t` and `p^K ∣ t * s₀ - 1`!
    have ht_ndvd : ¬ (p : ℤ) ∣ t := by
      intro hd
      have hKpos : 1 ≤ K := by dsimp only [K]; nlinarith
      have h1 : (p : ℤ) ∣ t * s₀ + q * (p : ℤ) ^ K :=
        dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
      rw [htq] at h1
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
      exact hp.out.not_dvd_one this
    -- Reduce `t * (s₁ / p)` and `t * (s₂ / p)` modulo `p ^ K` to nonnegative integers `u₁, u₂ : ℕ`!
    let v₁ : ℤ := t * (s₁ / (p : ℤ))
    let v₂ : ℤ := t * (s₂ / (p : ℤ))
    have hpK_pos : (0 : ℤ) < (p : ℤ) ^ K := pow_pos (Int.natCast_pos.mpr hp.out.pos) K
    let u₁ : ℕ := (v₁ % (p : ℤ) ^ K).toNat
    let u₂ : ℕ := (v₂ % (p : ℤ) ^ K).toNat
    have hu₁_dvd : (p : ℤ) ^ K ∣ v₁ - (u₁ : ℤ) := by
      have hnn : 0 ≤ v₁ % (p : ℤ) ^ K := Int.emod_nonneg v₁ (ne_of_gt hpK_pos)
      rw [Int.toNat_of_nonneg hnn]
      exact ⟨v₁ / (p : ℤ) ^ K, by linarith [Int.emod_add_mul_ediv v₁ ((p : ℤ) ^ K)]⟩
    have hu₂_dvd : (p : ℤ) ^ K ∣ v₂ - (u₂ : ℤ) := by
      have hnn : 0 ≤ v₂ % (p : ℤ) ^ K := Int.emod_nonneg v₂ (ne_of_gt hpK_pos)
      rw [Int.toNat_of_nonneg hnn]
      exact ⟨v₂ / (p : ℤ) ^ K, by linarith [Int.emod_add_mul_ediv v₂ ((p : ℤ) ^ K)]⟩
    -- Check `t • x ≡ xChart P u₁ u₂ (mod p^K)` coordinatewise!
    have hcoord : ∀ i : Fin 3, (p : ℤ) ^ K ∣ (t • x) i - xChart P u₁ u₂ i := by
      intro i
      have hrec := congrFun ((P.chart).reconstruct x) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrec ⊢
      have hs1_eq : (p : ℤ) * (s₁ / (p : ℤ)) = s₁ := Int.mul_ediv_cancel' hs₁_dvd
      have hs2_eq : (p : ℤ) * (s₂ / (p : ℤ)) = s₂ := Int.mul_ediv_cancel' hs₂_dvd
      have hdiff : t * x i - xChart P u₁ u₂ i =
          (t * s₀ - 1) * P.intVec i +
          (p : ℤ) * (v₁ - (u₁ : ℤ)) * (P.chart).e1 i +
          (p : ℤ) * (v₂ - (u₂ : ℤ)) * (P.chart).e2 i := by
        dsimp only [xChart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s₀, s₁, s₂, v₁, v₂] at hrec ⊢
        linear_combination t * hrec + (P.chart).e1 i * (t * hs1_eq.symm) + (P.chart).e2 i * (t * hs2_eq.symm)
      rw [hdiff]
      have hts₀ : (p : ℤ) ^ K ∣ t * s₀ - 1 := ⟨-q, by linear_combination htq⟩
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_left hts₀ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu₁_dvd _) _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu₂_dvd _) _)
    have hdiff_eval := eval_sub_dvd_of_coord_dvd hcoord F
    have htx_dvd : (p : ℤ) ^ K ∣ MvPolynomial.eval (t • x) F :=
      (dvd_sub_left (hchart P u₁ u₂)).mp hdiff_eval
    rw [hdeg.eval_smul] at htx_dvd
    have ht_pow_cop : IsCoprime ((p : ℤ) ^ K) (t ^ (p * (p ^ 2 + p + 1))) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      exact ((hp_int.coprime_iff_not_dvd.mpr ht_ndvd).pow_left).pow_right
    exact ht_pow_cop.dvd_of_dvd_mul_left htx_dvd

-- =============================================================================
-- Universal Separator `U_P^*` and Allowed-Index Delta-Function Patches `D^*_{P, idx}`
-- =============================================================================

/-- The universal degree-`p³` separator polynomial `U_P^*` at point `P : P2 p`:
`(y₀·x)^p * ∏_{L ∈ linesNotThrough P \ {L_bad}} ((L·x)^p - p^{p-1} (L·x) (y₀·x)^{p-1})`. -/
noncomputable def universalSep (P : P2 p) : MvPolynomial (Fin 3) ℤ :=
  (linForm (P.chart).y0) ^ p *
    ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
      ((linForm L.intVec) ^ p -
        MvPolynomial.C ((p : ℤ) ^ (p - 1)) * linForm L.intVec * (linForm (P.chart).y0) ^ (p - 1))

lemma isHomogeneous_universalSep (P : P2 p) :
    (universalSep P).IsHomogeneous (p ^ 3) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  unfold universalSep
  have hLbad_mem : (P.chart).y0_mod_line ∈ P2.linesNotThrough P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, P2.chart_y0_not_incident P⟩
  have hcard : ((P2.linesNotThrough P).erase (P.chart).y0_mod_line).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem hLbad_mem, P2.card_linesNotThrough]
  have h1 : ((linForm (P.chart).y0) ^ p).IsHomogeneous p := by
    have h := (isHomogeneous_linForm (P.chart).y0).pow p
    rwa [one_mul] at h
  have h2 : (∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
      ((linForm L.intVec) ^ p -
        MvPolynomial.C ((p : ℤ) ^ (p - 1)) * linForm L.intVec * (linForm (P.chart).y0) ^ (p - 1))).IsHomogeneous
      (((P2.linesNotThrough P).erase (P.chart).y0_mod_line).card * p) := by
    apply isHomogeneous_prod_const
    intro L _
    have ha : ((linForm L.intVec) ^ p).IsHomogeneous p := by
      have h := (isHomogeneous_linForm L.intVec).pow p
      rwa [one_mul] at h
    have hb : (MvPolynomial.C ((p : ℤ) ^ (p - 1)) * linForm L.intVec *
        (linForm (P.chart).y0) ^ (p - 1)).IsHomogeneous p := by
      have h1' := (MvPolynomial.isHomogeneous_C (Fin 3) ((p : ℤ) ^ (p - 1))).mul
        (isHomogeneous_linForm L.intVec)
      have h2' := (isHomogeneous_linForm (P.chart).y0).pow (p - 1)
      have h3' := h1'.mul h2'
      rwa [show 0 + 1 + 1 * (p - 1) = p by omega] at h3'
    exact ha.sub hb
  have hdeg : p + ((P2.linesNotThrough P).erase (P.chart).y0_mod_line).card * p = p ^ 3 := by
    rw [hcard]
    zify [show 1 ≤ p ^ 2 by nlinarith]; ring
  rw [← hdeg]
  exact h1.mul h2

/-- Constant nonzero value of `universalSep P` modulo `p` on `xChart P u₁ u₂`. -/
def universalSepConst (P : P2 p) : ZMod p :=
  ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line, dot3 L.vec P.vec

lemma universalSepConst_ne_zero (P : P2 p) : universalSepConst P ≠ 0 := by
  unfold universalSepConst
  intro h0
  obtain ⟨L, hL, hL0⟩ := Finset.prod_eq_zero_iff.mp h0
  have hnot := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL)).2
  exact hnot hL0

lemma eval_universalSep_xChart_mod_p (P : P2 p) (u₁ u₂ : ℕ) :
    ((MvPolynomial.eval (xChart P u₁ u₂) (universalSep P) : ℤ) : ZMod p) = universalSepConst P := by
  have hp2 : 2 ≤ p := hp.out.two_le
  simp only [universalSep, map_mul, map_pow, map_prod, map_sub, MvPolynomial.eval_C, eval_linForm,
    dot3_y0_xChart, one_pow, one_mul, Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, ZMod.natCast_self, zero_pow (by omega : p - 1 ≠ 0), zero_mul, sub_zero]
  unfold universalSepConst
  refine Finset.prod_congr rfl (fun L _ => ?_)
  have hdot : ((dot3 L.intVec (xChart P u₁ u₂) : ℤ) : ZMod p) = dot3 L.vec P.vec := by
    simp only [xChart, dot3_add_right, dot3_smul_right, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec P.intVec).symm
    simpa only [Int.coe_castRingHom, P2.intVec_cast] using h
  rw [hdot, ZMod.pow_card]

/-- Exponent `v_idx`, slack `s_idx`, and power-of-`p` prefactor `E_idx` for an allowed 4-digit index. -/
def idxI (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : ℕ := idx.1.val + p * idx.2.2.1.val
def idxJ (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : ℕ := idx.2.1.val + p * idx.2.2.2.val
def idxVal (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : ℕ :=
  idxI p idx + idxJ p idx + idx.2.2.1.val + idx.2.2.2.val
def idxSlack (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : ℕ :=
  p * (p + 1) - (idxI p idx + idxJ p idx)
def idxExp (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : ℕ :=
  (p ^ 2 + 2 * p) - idxVal p idx

lemma allowed_idx_bounds {idx : Fin p × Fin p × Fin p × Fin p} (h : IsAllowedIdx p idx) :
    idxI p idx + idxJ p idx ≤ p ^ 2 ∧
    p ≤ idxSlack p idx ∧
    idxVal p idx ≤ p ^ 2 + p - 1 ∧
    p + 1 ≤ idxExp p idx := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hi₀ : idx.1.val < p := idx.1.isLt
  have hj₀ : idx.2.1.val < p := idx.2.1.isLt
  have hi₁ : idx.2.2.1.val < p := idx.2.2.1.isLt
  have hj₁ : idx.2.2.2.val < p := idx.2.2.2.isLt
  unfold idxI idxJ idxVal idxSlack idxExp
  rcases h with h1 | ⟨h1, h2⟩
  · have hsum : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) ≤ p ^ 2 := by
      nlinarith
    have hslack : p ≤ p * (p + 1) - (idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val)) := by
      have hle : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) ≤ p * (p + 1) := by
        nlinarith
      zify [hle]; nlinarith
    have hval : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) +
        idx.2.2.1.val + idx.2.2.2.val ≤ p ^ 2 + p - 1 := by
      zify [show 1 ≤ p ^ 2 + p by nlinarith]; nlinarith
    have hexp : p + 1 ≤ p ^ 2 + 2 * p - (idx.1.val + p * idx.2.2.1.val +
        (idx.2.1.val + p * idx.2.2.2.val) + idx.2.2.1.val + idx.2.2.2.val) := by
      have hle : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) +
          idx.2.2.1.val + idx.2.2.2.val ≤ p ^ 2 + 2 * p := by nlinarith
      zify [hle]; nlinarith
    exact ⟨hsum, hslack, hval, hexp⟩
  · have hsum : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) ≤ p ^ 2 := by
      nlinarith
    have hslack : p ≤ p * (p + 1) - (idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val)) := by
      have hle : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) ≤ p * (p + 1) := by
        nlinarith
      zify [hle]; nlinarith
    have hval : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) +
        idx.2.2.1.val + idx.2.2.2.val ≤ p ^ 2 + p - 1 := by
      zify [show 1 ≤ p ^ 2 + p by nlinarith]; nlinarith
    have hexp : p + 1 ≤ p ^ 2 + 2 * p - (idx.1.val + p * idx.2.2.1.val +
        (idx.2.1.val + p * idx.2.2.2.val) + idx.2.2.1.val + idx.2.2.2.val) := by
      have hle : idx.1.val + p * idx.2.2.1.val + (idx.2.1.val + p * idx.2.2.2.val) +
          idx.2.2.1.val + idx.2.2.2.val ≤ p ^ 2 + 2 * p := by nlinarith
      zify [hle]; nlinarith
    exact ⟨hsum, hslack, hval, hexp⟩

/-- The homogeneous degree-`p(p² + p + 1)` delta-function patch polynomial `D^*_{P, idx}`. -/
noncomputable def patchPoly (P : P2 p) (idx : Fin p × Fin p × Fin p × Fin p) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.C ((p : ℤ) ^ idxExp p idx) *
  universalSep P *
  (linForm (P.chart).y0) ^ idxSlack p idx *
  (∏ a ∈ Finset.range (idxI p idx),
    (linForm (P.chart).y1 - MvPolynomial.C ((a : ℤ) * (p : ℤ)) * linForm (P.chart).y0)) *
  (∏ b ∈ Finset.range (idxJ p idx),
    (linForm (P.chart).y2 - MvPolynomial.C ((b : ℤ) * (p : ℤ)) * linForm (P.chart).y0))

lemma isHomogeneous_patchPoly (P : P2 p) {idx : Fin p × Fin p × Fin p × Fin p}
    (hallow : IsAllowedIdx p idx) :
    (patchPoly P idx).IsHomogeneous (p * (p ^ 2 + p + 1)) := by
  have hb := allowed_idx_bounds hallow
  unfold patchPoly
  have h1 : (MvPolynomial.C ((p : ℤ) ^ idxExp p idx) * universalSep P).IsHomogeneous (p ^ 3) := by
    have h := (MvPolynomial.isHomogeneous_C (Fin 3) ((p : ℤ) ^ idxExp p idx)).mul (isHomogeneous_universalSep P)
    rwa [zero_add] at h
  have h2 : ((linForm (P.chart).y0) ^ idxSlack p idx).IsHomogeneous (idxSlack p idx) := by
    have h := (isHomogeneous_linForm (P.chart).y0).pow (idxSlack p idx)
    rwa [one_mul] at h
  have h3 : (∏ a ∈ Finset.range (idxI p idx),
      (linForm (P.chart).y1 - MvPolynomial.C ((a : ℤ) * (p : ℤ)) * linForm (P.chart).y0)).IsHomogeneous
      (idxI p idx) := by
    have h := isHomogeneous_prod_const (Finset.range (idxI p idx))
      (fun a => linForm (P.chart).y1 - MvPolynomial.C ((a : ℤ) * (p : ℤ)) * linForm (P.chart).y0) 1
      (fun a _ => (isHomogeneous_linForm _).sub (by
        have hc := (MvPolynomial.isHomogeneous_C (Fin 3) ((a : ℤ) * (p : ℤ))).mul
          (isHomogeneous_linForm (P.chart).y0)
        rwa [zero_add] at hc))
    rwa [Finset.card_range, mul_one] at h
  have h4 : (∏ b ∈ Finset.range (idxJ p idx),
      (linForm (P.chart).y2 - MvPolynomial.C ((b : ℤ) * (p : ℤ)) * linForm (P.chart).y0)).IsHomogeneous
      (idxJ p idx) := by
    have h := isHomogeneous_prod_const (Finset.range (idxJ p idx))
      (fun b => linForm (P.chart).y2 - MvPolynomial.C ((b : ℤ) * (p : ℤ)) * linForm (P.chart).y0) 1
      (fun b _ => (isHomogeneous_linForm _).sub (by
        have hc := (MvPolynomial.isHomogeneous_C (Fin 3) ((b : ℤ) * (p : ℤ))).mul
          (isHomogeneous_linForm (P.chart).y0)
        rwa [zero_add] at hc))
    rwa [Finset.card_range, mul_one] at h
  have hdeg : p ^ 3 + idxSlack p idx + idxI p idx + idxJ p idx = p * (p ^ 2 + p + 1) := by
    unfold idxSlack
    have hle : idxI p idx + idxJ p idx ≤ p * (p + 1) := by nlinarith [hb.1]
    zify [hle]; ring
  rw [← hdeg]
  exact ((h1.mul h2).mul h3).mul h4

/-- Mod-`p` vanishing of every allowed patch `patchPoly P idx` (since `idxExp ≥ p + 1 ≥ 1`). -/
lemma map_patchPoly_eq_zero (P : P2 p) {idx : Fin p × Fin p × Fin p × Fin p}
    (hallow : IsAllowedIdx p idx) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (patchPoly P idx) = 0 := by
  have hE := (allowed_idx_bounds hallow).2.2.2
  simp only [patchPoly, map_mul, MvPolynomial.map_C, Int.coe_castRingHom, Int.cast_pow,
    Int.cast_natCast, ZMod.natCast_self, zero_pow (by omega : idxExp p idx ≠ 0), map_zero, zero_mul]

/-- **2-Line Off-Chart Vanishing Theorem**:
For EVERY `R ≠ P` and EVERY `u₁, u₂ : ℕ`, `p ^ ((p + 1) ^ 2) ∣ eval (xChart R u₁ u₂) (patchPoly P idx)`. -/
lemma patchPoly_off_chart_dvd {P R : P2 p} (hRP : R ≠ P) {idx : Fin p × Fin p × Fin p × Fin p}
    (hallow : IsAllowedIdx p idx) (u₁ u₂ : ℕ) :
    (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval (xChart R u₁ u₂) (patchPoly P idx) := by
  have hb := allowed_idx_bounds hallow
  let x := xChart R u₁ u₂
  -- Helper: `p ∣ dot3 v x` iff `dot3 (v mod p) R.vec = 0`!
  have hdvd_iff : ∀ v : Fin 3 → ℤ,
      (p : ℤ) ∣ dot3 v x ↔ dot3 (fun i => (v i : ZMod p)) R.vec = 0 := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdot : ((dot3 v x : ℤ) : ZMod p) = dot3 (fun i => (v i : ZMod p)) R.vec := by
      simp only [x, xChart, dot3_add_right, dot3_smul_right, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      have h := (dot3_map (Int.castRingHom (ZMod p)) v R.intVec).symm
      simpa only [Int.coe_castRingHom, P2.intVec_cast] using h
    rw [hdot]
  have hy0_iff : (p : ℤ) ∣ dot3 (P.chart).y0 x ↔ P2.incident (P.chart).y0_mod_line R := by
    rw [hdvd_iff]
    have hy0_eq : (fun i => ((P.chart).y0 i : ZMod p)) = (P.chart).y0_mod_line.vec :=
      funext (P.chart).y0_cast
    rw [hy0_eq]; rfl
  -- Count lines in `linesNotThrough P` that are incident to `R`: there are EXACTLY `p` of them!
  let S_R := (P2.linesNotThrough P).filter (fun L => P2.incident L R)
  have hSR_card : S_R.card = p := by
    obtain ⟨L_PR, ⟨h1, h2⟩, huniq⟩ := P2.exists_unique_joining_line hRP.symm
    have hS_eq : S_R = (P2.linesThrough R).erase L_PR := by
      ext L
      simp only [S_R, P2.linesNotThrough, P2.linesThrough, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hnotP, hR⟩
        exact ⟨fun heq => hnotP (heq ▸ h1), hR⟩
      · rintro ⟨hne, hR⟩
        exact ⟨fun hP => hne (huniq L ⟨hP, hR⟩), hR⟩
    have hmem : L_PR ∈ P2.linesThrough R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    rw [hS_eq, Finset.card_erase_of_mem hmem, P2.card_linesThrough R]
    omega
  -- Split on whether `R` lies on `L_bad = (P.chart).y0_mod_line`!
  by_cases hbad : P2.incident (P.chart).y0_mod_line R
  · -- Case B (`R ∈ L_bad`): `p^p ∣ (y₀·x)^p`, `p^{p(p-1)} ∣ prod_L`, `p^{s_idx} ∣ (y₀·x)^{s_idx}`, `p^{E_idx}`!
    have hy0_dvd : (p : ℤ) ∣ dot3 (P.chart).y0 x := hy0_iff.mpr hbad
    have h1 : (p : ℤ) ^ p ∣ (dot3 (P.chart).y0 x) ^ p := pow_dvd_pow_of_dvd hy0_dvd p
    have h2 : (p : ℤ) ^ idxSlack p idx ∣ (dot3 (P.chart).y0 x) ^ idxSlack p idx :=
      pow_dvd_pow_of_dvd hy0_dvd _
    -- `S_R.erase L_bad` has `p - 1` lines, each contributing `p^p`!
    let S_sub := S_R.erase (P.chart).y0_mod_line
    have hS_sub_sub : S_sub ⊆ (P2.linesNotThrough P).erase (P.chart).y0_mod_line := by
      intro L hL
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hL,
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL)).1⟩
    have hLbad_in_SR : (P.chart).y0_mod_line ∈ S_R :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P2.chart_y0_not_incident P⟩, hbad⟩
    have hS_sub_card : S_sub.card = p - 1 := by
      rw [Finset.card_erase_of_mem hLbad_in_SR, hSR_card]
    have hprod_dvd : (p : ℤ) ^ (p * (p - 1)) ∣
        ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
          ((dot3 L.intVec x) ^ p -
            (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1)) := by
      rw [← Finset.prod_sdiff hS_sub_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have heach : ∀ L ∈ S_sub, (p : ℤ) ^ p ∣
          (dot3 L.intVec x) ^ p -
            (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1) := by
        intro L hL
        have hLR : P2.incident L R := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL)).2
        have hLx : (p : ℤ) ∣ dot3 L.intVec x := by
          rw [hdvd_iff]; simp only [P2.intVec_cast]; exact hLR
        exact dvd_pow_p_Q hLx
      have hdp := Finset.prod_dvd_prod_of_dvd _ _ heach
      rw [Finset.prod_const, ← pow_mul, hS_sub_card] at hdp
      exact hdp
    have hexp_sum : (p + 1) ^ 2 ≤ idxExp p idx + p + p * (p - 1) + idxSlack p idx := by
      have hp2 : 2 ≤ p := hp.out.two_le
      zify [show 1 ≤ p by omega] at hb ⊢; nlinarith
    simp only [patchPoly, universalSep, map_mul, map_pow, map_prod, map_sub, MvPolynomial.eval_C,
      eval_linForm]
    have hmul : (p : ℤ) ^ (idxExp p idx + p + p * (p - 1) + idxSlack p idx) ∣
        (p : ℤ) ^ idxExp p idx *
          ((dot3 (P.chart).y0 x) ^ p *
            ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
              ((dot3 L.intVec x) ^ p -
                (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1))) *
          (dot3 (P.chart).y0 x) ^ idxSlack p idx := by
      have hA : (p : ℤ) ^ (p + p * (p - 1)) ∣
          (dot3 (P.chart).y0 x) ^ p *
            ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
              ((dot3 L.intVec x) ^ p -
                (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1)) := by
        rw [pow_add]; exact mul_dvd_mul h1 hprod_dvd
      have hB : (p : ℤ) ^ (idxExp p idx + (p + p * (p - 1))) ∣
          (p : ℤ) ^ idxExp p idx *
            ((dot3 (P.chart).y0 x) ^ p *
              ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
                ((dot3 L.intVec x) ^ p -
                  (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1))) := by
        rw [pow_add]; exact mul_dvd_mul dvd_rfl hA
      have hC := mul_dvd_mul hB h2
      rw [← pow_add] at hC
      simpa only [add_assoc] using hC
    exact dvd_trans (pow_dvd_pow (p : ℤ) hexp_sum)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmul _) _)
  · -- Case A (`R ∉ L_bad`): ALL `p` lines in `S_R` lie in `(linesNotThrough P).erase L_bad`
    -- and satisfy `¬ p ∣ y₀·x`, so each contributes `p^(p + 1)` -> `p^(p(p+1)) * p^{E_idx} ≥ p^{(p+1)²}`!
    have hy0_ndvd : ¬ (p : ℤ) ∣ dot3 (P.chart).y0 x := fun hd => hbad (hy0_iff.mp hd)
    have hSR_sub : S_R ⊆ (P2.linesNotThrough P).erase (P.chart).y0_mod_line := by
      intro L hL
      obtain ⟨hLnotP, hLR⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_erase.mpr ⟨fun heq => hbad (heq ▸ hLR), hLnotP⟩
    have hprod_dvd : (p : ℤ) ^ ((p + 1) * p) ∣
        ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
          ((dot3 L.intVec x) ^ p -
            (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1)) := by
      rw [← Finset.prod_sdiff hSR_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have heach : ∀ L ∈ S_R, (p : ℤ) ^ (p + 1) ∣
          (dot3 L.intVec x) ^ p -
            (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1) := by
        intro L hL
        have hLR : P2.incident L R := (Finset.mem_filter.mp hL).2
        have hLx : (p : ℤ) ∣ dot3 L.intVec x := by
          rw [hdvd_iff]; simp only [P2.intVec_cast]; exact hLR
        exact dvd_pow_p_succ_Q hLx hy0_ndvd
      have hdp := Finset.prod_dvd_prod_of_dvd _ _ heach
      rw [Finset.prod_const, ← pow_mul, hSR_card] at hdp
      exact hdp
    have hexp_sum : (p + 1) ^ 2 ≤ idxExp p idx + (p + 1) * p := by nlinarith [hb.2.2.2]
    simp only [patchPoly, universalSep, map_mul, map_pow, map_prod, map_sub, MvPolynomial.eval_C,
      eval_linForm]
    have hmul : (p : ℤ) ^ (idxExp p idx + (p + 1) * p) ∣
        (p : ℤ) ^ idxExp p idx *
          ((dot3 (P.chart).y0 x) ^ p *
            ∏ L ∈ (P2.linesNotThrough P).erase (P.chart).y0_mod_line,
              ((dot3 L.intVec x) ^ p -
                (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (P.chart).y0 x) ^ (p - 1))) := by
      rw [pow_add]
      exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right hprod_dvd _)
    exact dvd_trans (pow_dvd_pow (p : ℤ) hexp_sum)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmul _) _) _)

/-- **On-Chart Exact Evaluation & Lucas Match for `patchPoly P idx`**:
There exists a nonzero scalar `κ ∈ (ZMod p)ˣ` (depending only on `P` and `idx`, NOT on `u₁, u₂`)
such that for all `u₁, u₂ : ℕ`:
1. `(p : ℤ) ^ (p^2 + 2*p) ∣ eval (xChart P u₁ u₂) (patchPoly P idx)`, and
2. `((eval (xChart P u₁ u₂) (patchPoly P idx) / p^(p^2 + 2*p) : ℤ) : ZMod p) =
    κ * mahlerBasis p idx (((u₁ : ZMod p), (u₂ : ZMod p)), (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p)))`. -/
lemma patchPoly_on_chart_eval (P : P2 p) {idx : Fin p × Fin p × Fin p × Fin p}
    (hallow : IsAllowedIdx p idx) :
    ∃ κ : ZMod p, κ ≠ 0 ∧ ∀ u₁ u₂ : ℕ,
      ∃ q : ℤ,
        MvPolynomial.eval (xChart P u₁ u₂) (patchPoly P idx) = (p : ℤ) ^ (p ^ 2 + 2 * p) * q ∧
        (q : ZMod p) = κ * mahlerBasis p idx
          (((u₁ : ZMod p), (u₂ : ZMod p)), (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))) := by
  have hb := allowed_idx_bounds hallow
  have hi_lt : idxI p idx < p ^ 2 := by
    unfold idxI; have := idx.1.isLt; have := idx.2.2.1.isLt; nlinarith
  have hj_lt : idxJ p idx < p ^ 2 := by
    unfold idxJ; have := idx.2.1.isLt; have := idx.2.2.2.isLt; nlinarith
  obtain ⟨fi, hfi_ndvd, hfi_eq⟩ := factorial_eq_pow_mul_coprime (p := p) hi_lt
  obtain ⟨fj, hfj_ndvd, hfj_eq⟩ := factorial_eq_pow_mul_coprime (p := p) hj_lt
  have hdiv_i : idxI p idx / p = idx.2.2.1.val := by
    unfold idxI
    rw [add_comm, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt idx.1.isLt, add_zero]
  have hdiv_j : idxJ p idx / p = idx.2.2.2.val := by
    unfold idxJ
    rw [add_comm, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt idx.2.1.isLt, add_zero]
  rw [hdiv_i] at hfi_eq
  rw [hdiv_j] at hfj_eq
  refine ⟨universalSepConst P * (fi : ZMod p) * (fj : ZMod p), ?_, fun u₁ u₂ => ?_⟩
  · refine mul_ne_zero (mul_ne_zero (universalSepConst_ne_zero P) ?_) ?_
    · exact fun h => hfi_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    · exact fun h => hfj_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · -- Falling factorial product `∏ a ∈ range i, (p * u - a * p) = p^i * (u.descFactorial i : ℤ)`.
    have hfall : ∀ (u i : ℕ),
        (∏ a ∈ Finset.range i, ((p : ℤ) * (u : ℤ) - (a : ℤ) * (p : ℤ))) =
          (p : ℤ) ^ i * ((i.factorial : ℤ) * (u.choose i : ℤ)) := by
      intro u i
      have hdesc : (∏ a ∈ Finset.range i, ((u : ℤ) - (a : ℤ))) = (u.descFactorial i : ℤ) := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
          by_cases hu : i ≤ u
          · rw [Nat.cast_sub hu, mul_comm]
          · have hlt : u < i := by omega
            have h0 : u.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
            simp [h0]
      have h1 : (∏ a ∈ Finset.range i, ((p : ℤ) * (u : ℤ) - (a : ℤ) * (p : ℤ))) =
          (p : ℤ) ^ i * ∏ a ∈ Finset.range i, ((u : ℤ) - (a : ℤ)) := by
        have hr : ∀ a : ℕ, (p : ℤ) * (u : ℤ) - (a : ℤ) * (p : ℤ) = (p : ℤ) * ((u : ℤ) - (a : ℤ)) :=
          fun a => by ring
        rw [Finset.prod_congr rfl (fun a _ => hr a), Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      rw [h1, hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    refine ⟨MvPolynomial.eval (xChart P u₁ u₂) (universalSep P) *
        (fi : ℤ) * (fj : ℤ) * (u₁.choose (idxI p idx) : ℤ) * (u₂.choose (idxJ p idx) : ℤ), ?_, ?_⟩
    · simp only [patchPoly, map_mul, map_pow, map_prod, map_sub, MvPolynomial.eval_C,
        eval_linForm, dot3_y0_xChart, dot3_y1_xChart, dot3_y2_xChart, one_pow, mul_one]
      rw [hfall u₁ (idxI p idx), hfall u₂ (idxJ p idx)]
      have hfiZ : ((idxI p idx).factorial : ℤ) = (p : ℤ) ^ idx.2.2.1.val * (fi : ℤ) := by
        exact_mod_cast hfi_eq
      have hfjZ : ((idxJ p idx).factorial : ℤ) = (p : ℤ) ^ idx.2.2.2.val * (fj : ℤ) := by
        exact_mod_cast hfj_eq
      rw [hfiZ, hfjZ]
      have hexp_eq : idxExp p idx + idxI p idx + idx.2.2.1.val + idxJ p idx + idx.2.2.2.val =
          p ^ 2 + 2 * p := by
        unfold idxExp idxVal
        have := hb.2.2.1
        omega
      have hpow_comb : (p : ℤ) ^ idxExp p idx * (p : ℤ) ^ idxI p idx * (p : ℤ) ^ idx.2.2.1.val *
          (p : ℤ) ^ idxJ p idx * (p : ℤ) ^ idx.2.2.2.val = (p : ℤ) ^ (p ^ 2 + 2 * p) := by
        simp only [← pow_add, hexp_eq]
      linear_combination
        (MvPolynomial.eval (xChart P u₁ u₂) (universalSep P) * (fi : ℤ) * (fj : ℤ) *
          (u₁.choose (idxI p idx) : ℤ) * (u₂.choose (idxJ p idx) : ℤ)) * hpow_comb
    · push_cast
      rw [eval_universalSep_xChart_mod_p P u₁ u₂]
      unfold idxI idxJ mahlerBasis
      rw [choose_cast_zmod_two_digits u₁ idx.1.val idx.2.2.1.val idx.1.isLt idx.2.2.1.isLt,
          choose_cast_zmod_two_digits u₂ idx.2.1.val idx.2.2.2.val idx.2.1.isLt idx.2.2.2.isLt]
      simp only [ZMod.val_natCast]
      ring

-- =============================================================================
-- Bad-Point-Centered Base Form `F0` and Local Defect Decomposition
-- =============================================================================

/-- Auxiliary line `M(L, P_*) ≠ L` through `P_*`. -/
noncomputable def auxLine (L Pstar : P2 p) : P2 p :=
  Classical.choose (P2.exists_other_line_through L Pstar)

lemma auxLine_incident (L Pstar : P2 p) : P2.incident (auxLine L Pstar) Pstar :=
  (Classical.choose_spec (P2.exists_other_line_through L Pstar)).1

lemma auxLine_ne (L Pstar : P2 p) : auxLine L Pstar ≠ L :=
  (Classical.choose_spec (P2.exists_other_line_through L Pstar)).2

/-- If `P` and `P_*` are distinct points on `L`, then `auxLine L P_*` does NOT pass through `P`! -/
lemma auxLine_not_incident_other {L Pstar P : P2 p}
    (hLP : P2.incident L P) (hLPstar : P2.incident L Pstar) (hne : P ≠ Pstar) :
    ¬ P2.incident (auxLine L Pstar) P := by
  intro hM
  obtain ⟨L0, _, huniq⟩ := P2.exists_unique_joining_line hne
  have h1 := huniq L ⟨hLP, hLPstar⟩
  have h2 := huniq (auxLine L Pstar) ⟨hM, auxLine_incident L Pstar⟩
  exact auxLine_ne L Pstar (h2.trans h1.symm)

/-- Separator line through `Q` avoiding `P_*` (for `Q ≠ P_*`). -/
noncomputable def sepLine (Pstar Q : P2 p) : P2 p :=
  if h : Q ≠ Pstar then Classical.choose (P2.exists_line_through_avoiding h) else P2.inf₂

lemma sepLine_incident {Pstar Q : P2 p} (h : Q ≠ Pstar) :
    P2.incident (sepLine Pstar Q) Q := by
  unfold sepLine
  rw [dite_eq_left h]
  exact (Classical.choose_spec (P2.exists_line_through_avoiding h)).1

lemma sepLine_not_incident {Pstar Q : P2 p} (h : Q ≠ Pstar) :
    ¬ P2.incident (sepLine Pstar Q) Pstar := by
  unfold sepLine
  rw [dite_eq_left h]
  exact (Classical.choose_spec (P2.exists_line_through_avoiding h)).2

/-- Unnormalized degree-`p` bump polynomial `G_raw(L, P_*)` vanishing mod `p` on `ptsOn L \ {P_*}`. -/
noncomputable def G_raw (L Pstar : P2 p) : MvPolynomial (Fin 3) ℤ :=
  ∏ Q ∈ (P2.ptsOn L).erase Pstar, linForm (sepLine Pstar Q).intVec

/-- Normalized degree-`p` bump polynomial `G(L, P_*)` with `G(L, P_*)(P_*) ≡ 1 (mod p)`. -/
noncomputable def G_poly (L Pstar : P2 p) : MvPolynomial (Fin 3) ℤ :=
  let v : ZMod p := ((MvPolynomial.eval Pstar.intVec (G_raw L Pstar) : ℤ) : ZMod p)
  MvPolynomial.C ((v⁻¹.val : ℕ) : ℤ) * G_raw L Pstar

lemma isHomogeneous_G_poly {L Pstar : P2 p} (h : P2.incident L Pstar) :
    (G_poly L Pstar).IsHomogeneous p := by
  unfold G_poly G_raw
  have hmem : Pstar ∈ P2.ptsOn L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hcard : ((P2.ptsOn L).erase Pstar).card = p := by
    rw [Finset.card_erase_of_mem hmem, P2.card_ptsOn L]; omega
  have hprod := isHomogeneous_prod_const ((P2.ptsOn L).erase Pstar)
    (fun Q => linForm (sepLine Pstar Q).intVec) 1 (fun Q _ => isHomogeneous_linForm _)
  rw [hcard, mul_one] at hprod
  have hc := (MvPolynomial.isHomogeneous_C (Fin 3)
    ((((MvPolynomial.eval Pstar.intVec
      (∏ Q ∈ (P2.ptsOn L).erase Pstar, linForm (sepLine Pstar Q).intVec) : ℤ) : ZMod p)⁻¹.val : ℕ) : ℤ)).mul hprod
  rwa [zero_add] at hc

lemma eval_G_poly_at_Pstar_mod_p (L Pstar : P2 p) :
    ((MvPolynomial.eval Pstar.intVec (G_poly L Pstar) : ℤ) : ZMod p) = 1 := by
  unfold G_poly
  simp only [map_mul, MvPolynomial.eval_C, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hne : ((MvPolynomial.eval Pstar.intVec (G_raw L Pstar) : ℤ) : ZMod p) ≠ 0 := by
    unfold G_raw
    simp only [map_prod, eval_linForm, Int.cast_prod]
    intro h0
    obtain ⟨Q, hQ, hQ0⟩ := Finset.prod_eq_zero_iff.mp h0
    have hdot : ((dot3 (sepLine Pstar Q).intVec Pstar.intVec : ℤ) : ZMod p) =
        dot3 (sepLine Pstar Q).vec Pstar.vec := by
      have h := (dot3_map (Int.castRingHom (ZMod p)) (sepLine Pstar Q).intVec Pstar.intVec).symm
      simpa only [Int.coe_castRingHom, P2.intVec_cast] using h
    rw [hdot] at hQ0
    exact sepLine_not_incident (Finset.ne_of_mem_erase hQ) hQ0
  exact inv_mul_cancel₀ hne

/-- Evaluation of `G_poly L P_*` on `xChart P u₁ u₂` when `P ∈ ptsOn L \ {P_*}`:
divisible by `p`, and `(eval / p) mod p` is an affine linear function of `(r₁, r₂)`! -/
lemma eval_G_poly_at_other_xChart {L Pstar P : P2 p}
    (hLP : P2.incident L P) (hne : P ≠ Pstar) :
    ∃ (α₁ α₂ β : ZMod p), ∀ u₁ u₂ : ℕ,
      ∃ q : ℤ,
        MvPolynomial.eval (xChart P u₁ u₂) (G_poly L Pstar) = (p : ℤ) * q ∧
        (q : ZMod p) = α₁ * (u₁ : ZMod p) + α₂ * (u₂ : ZMod p) + β := by
  have hP_mem : P ∈ (P2.ptsOn L).erase Pstar :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLP⟩⟩
  let N_P := sepLine Pstar P
  have hNP_inc : P2.incident N_P P := sepLine_incident hne
  have hNP_dvd : (p : ℤ) ∣ dot3 N_P.intVec P.intVec := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := (dot3_map (Int.castRingHom (ZMod p)) N_P.intVec P.intVec).symm
    simp only [Int.coe_castRingHom, P2.intVec_cast] at h
    rw [h]; exact hNP_inc
  let cN : ℤ := dot3 N_P.intVec P.intVec / (p : ℤ)
  have hcN : (p : ℤ) * cN = dot3 N_P.intVec P.intVec := Int.mul_ediv_cancel' hNP_dvd
  let γ : ℤ := ((((MvPolynomial.eval Pstar.intVec (G_raw L Pstar) : ℤ) : ZMod p)⁻¹.val : ℕ) : ℤ)
  let C_rest : ZMod p :=
    (γ : ZMod p) * ∏ Q ∈ ((P2.ptsOn L).erase Pstar).erase P, dot3 (sepLine Pstar Q).vec P.vec
  refine ⟨C_rest * ((dot3 N_P.intVec (P.chart).e1 : ℤ) : ZMod p),
          C_rest * ((dot3 N_P.intVec (P.chart).e2 : ℤ) : ZMod p),
          C_rest * (cN : ZMod p), fun u₁ u₂ => ?_⟩
  let x := xChart P u₁ u₂
  let rest_int : ℤ := γ * ∏ Q ∈ ((P2.ptsOn L).erase Pstar).erase P, dot3 (sepLine Pstar Q).intVec x
  refine ⟨rest_int * (dot3 N_P.intVec (P.chart).e1 * (u₁ : ℤ) +
      dot3 N_P.intVec (P.chart).e2 * (u₂ : ℤ) + cN), ?_, ?_⟩
  · change MvPolynomial.eval x (MvPolynomial.C γ * G_raw L Pstar) = _
    rw [map_mul, MvPolynomial.eval_C]
    unfold G_raw
    rw [map_prod]
    simp only [eval_linForm]
    rw [← Finset.mul_prod_erase ((P2.ptsOn L).erase Pstar) (fun Q => dot3 (sepLine Pstar Q).intVec x) hP_mem]
    have hNP_x : dot3 N_P.intVec x =
        (p : ℤ) * (dot3 N_P.intVec (P.chart).e1 * (u₁ : ℤ) +
          dot3 N_P.intVec (P.chart).e2 * (u₂ : ℤ) + cN) := by
      simp only [x, xChart, dot3_add_right, dot3_smul_right]
      linear_combination -hcN
    dsimp only [rest_int]
    change γ * (dot3 N_P.intVec x * _) = _
    rw [hNP_x]; ring
  · have hrest_mod : (rest_int : ZMod p) = C_rest := by
      dsimp only [rest_int, C_rest]
      push_cast
      congr 1
      refine Finset.prod_congr rfl (fun Q _ => ?_)
      simp only [x, xChart, dot3_add_right, dot3_smul_right, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      have h := (dot3_map (Int.castRingHom (ZMod p)) (sepLine Pstar Q).intVec P.intVec).symm
      simpa only [Int.coe_castRingHom, P2.intVec_cast] using h
    push_cast
    rw [hrest_mod]
    ring

/-- The bad-point-centered degree-`p` factor `Q_{L, P_*}`. -/
noncomputable def Q_factor (L Pstar : P2 p) : MvPolynomial (Fin 3) ℤ :=
  let cLP : ℤ := (dot3 L.intVec Pstar.intVec) / (p : ℤ)
  (linForm L.intVec) ^ p -
  MvPolynomial.C ((p : ℤ) ^ (p - 1)) * linForm L.intVec * (linForm (auxLine L Pstar).intVec) ^ (p - 1) -
  MvPolynomial.C ((p : ℤ) ^ p * cLP) * G_poly L Pstar

lemma isHomogeneous_Q_factor {L Pstar : P2 p} (h : P2.incident L Pstar) :
    (Q_factor L Pstar).IsHomogeneous p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  unfold Q_factor
  have h1 : ((linForm L.intVec) ^ p).IsHomogeneous p := by
    have hp' := (isHomogeneous_linForm L.intVec).pow p
    rwa [one_mul] at hp'
  have h2 : (MvPolynomial.C ((p : ℤ) ^ (p - 1)) * linForm L.intVec *
      (linForm (auxLine L Pstar).intVec) ^ (p - 1)).IsHomogeneous p := by
    have h1' := (MvPolynomial.isHomogeneous_C (Fin 3) ((p : ℤ) ^ (p - 1))).mul (isHomogeneous_linForm L.intVec)
    have h2' := (isHomogeneous_linForm (auxLine L Pstar).intVec).pow (p - 1)
    have h3' := h1'.mul h2'
    rwa [show 0 + 1 + 1 * (p - 1) = p by omega] at h3'
  have h3 : (MvPolynomial.C ((p : ℤ) ^ p * (dot3 L.intVec Pstar.intVec / (p : ℤ))) * G_poly L Pstar).IsHomogeneous p := by
    have hc := (MvPolynomial.isHomogeneous_C (Fin 3)
      ((p : ℤ) ^ p * (dot3 L.intVec Pstar.intVec / (p : ℤ)))).mul (isHomogeneous_G_poly h)
    rwa [zero_add] at hc
  exact (h1.sub h2).sub h3

lemma map_Q_factor (L Pstar : P2 p) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (Q_factor L Pstar) =
      (linFormZMod L.vec) ^ p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  simp only [Q_factor, map_sub, map_mul, map_pow, MvPolynomial.map_C, map_linForm,
    Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self,
    zero_pow (by omega : p - 1 ≠ 0), zero_pow (by omega : p ≠ 0), zero_mul, map_zero, sub_zero]
  congr 2; funext i; exact P2.intVec_cast L i

/-- **Bad-line evaluation (`P_* = P`, `L = lineOfSlope P i`)**:
`eval (xChart P u₁ u₂) (Q_factor L P) = p^p * q` with `(q : ZMod p) = lineOfSlopeScalar P i * slopeEval i r`! -/
lemma eval_Q_factor_bad (P : P2 p) (i : Option (ZMod p)) (u₁ u₂ : ℕ) :
    ∃ q : ℤ,
      MvPolynomial.eval (xChart P u₁ u₂) (Q_factor (P2.lineOfSlope P i) P) = (p : ℤ) ^ p * q ∧
      (q : ZMod p) = P2.lineOfSlopeScalar P i * slopeEval i ((u₁ : ZMod p), (u₂ : ZMod p)) := by
  let L := P2.lineOfSlope P i
  have hLP : P2.incident L P := P2.lineOfSlope_incident P i
  let x := xChart P u₁ u₂
  have hLP_dvd : (p : ℤ) ∣ dot3 L.intVec P.intVec := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec P.intVec).symm
    simp only [Int.coe_castRingHom, P2.intVec_cast] at h
    rw [h]; exact hLP
  let cLP : ℤ := dot3 L.intVec P.intVec / (p : ℤ)
  have hcLP : (p : ℤ) * cLP = dot3 L.intVec P.intVec := Int.mul_ediv_cancel' hLP_dvd
  let a₁ : ℤ := dot3 L.intVec (P.chart).e1
  let a₂ : ℤ := dot3 L.intVec (P.chart).e2
  have hLx : dot3 L.intVec x = (p : ℤ) * (cLP + a₁ * (u₁ : ℤ) + a₂ * (u₂ : ℤ)) := by
    simp only [x, xChart, dot3_add_right, dot3_smul_right, a₁, a₂]
    linear_combination -hcLP
  have hMx_dvd : (p : ℤ) ∣ dot3 (auxLine L P).intVec x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [x, xChart, dot3_add_right, dot3_smul_right, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    have h := (dot3_map (Int.castRingHom (ZMod p)) (auxLine L P).intVec P.intVec).symm
    simp only [Int.coe_castRingHom, P2.intVec_cast] at h
    rw [h]; exact auxLine_incident L P
  have hterm2_dvd : (p : ℤ) ^ (p + 1) ∣
      (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (auxLine L P).intVec x) ^ (p - 1) :=
    dvd_pow_p_succ_second_term ⟨cLP + a₁ * (u₁ : ℤ) + a₂ * (u₂ : ℤ), hLx⟩ hMx_dvd
  obtain ⟨q₂, hq₂⟩ := hterm2_dvd
  refine ⟨(cLP + a₁ * (u₁ : ℤ) + a₂ * (u₂ : ℤ)) ^ p - (p : ℤ) * q₂ -
      cLP * MvPolynomial.eval x (G_poly L P), ?_, ?_⟩
  · simp only [Q_factor, map_sub, map_mul, map_pow, MvPolynomial.eval_C, eval_linForm]
    change (dot3 L.intVec x) ^ p -
        (p : ℤ) ^ (p - 1) * dot3 L.intVec x * (dot3 (auxLine L P).intVec x) ^ (p - 1) -
        (p : ℤ) ^ p * cLP * MvPolynomial.eval x (G_poly L P) = _
    rw [hq₂, hLx, mul_pow, pow_succ]
    ring
  · have hG_mod : ((MvPolynomial.eval x (G_poly L P) : ℤ) : ZMod p) = 1 := by
      have hcoord : ∀ j : Fin 3, (p : ℤ) ∣ x j - P.intVec j := by
        intro j
        simp only [x, xChart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨(u₁ : ℤ) * (P.chart).e1 j + (u₂ : ℤ) * (P.chart).e2 j, by ring⟩
      have hdiff := eval_sub_dvd_of_coord_dvd hcoord (G_poly L P)
      have h0 : ((MvPolynomial.eval x (G_poly L P) - MvPolynomial.eval P.intVec (G_poly L P) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiff
      rw [Int.cast_sub, eval_G_poly_at_Pstar_mod_p L P] at h0
      exact sub_eq_zero.mp h0
    have ha_mod : ((a₁ : ZMod p), (a₂ : ZMod p)) =
        (P2.lineOfSlopeScalar P i * (P2.canonSlope i).1,
         P2.lineOfSlopeScalar P i * (P2.canonSlope i).2) := by
      have h1 : (a₁ : ZMod p) = (P2.localSlope P L).1 := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec (P.chart).e1).symm
        simpa only [Int.coe_castRingHom, P2.intVec_cast, a₁, P2.localSlope] using h
      have h2 : (a₂ : ZMod p) = (P2.localSlope P L).2 := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec (P.chart).e2).symm
        simpa only [Int.coe_castRingHom, P2.intVec_cast, a₂, P2.localSlope] using h
      rw [h1, h2, P2.localSlope_lineOfSlope]
    push_cast
    rw [ZMod.pow_card, ZMod.natCast_self, zero_mul, sub_zero, hG_mod, mul_one,
      (Prod.mk.inj ha_mod).1, (Prod.mk.inj ha_mod).2]
    cases i with
    | none => simp [P2.canonSlope, slopeEval]
    | some t => simp [P2.canonSlope, slopeEval]; ring

/-- **Good-line evaluation (`P_* ≠ P`, `L = lineOfSlope P k`)**:
There exists `ψ : (ZMod p)² → ZMod p` with `(3 ≤ p → ψ ∈ rPolySpan p (p - 1))` such that for
all `u₁, u₂ : ℕ`, `eval (xChart P u₁ u₂) (Q_factor L P_*) = p^(p + 1) * q` where
`(q : ZMod p) = lineOfSlopeScalar P k * (-slopeEval k (v - w r) + mixedCarry k r + ψ r)`! -/
lemma eval_Q_factor_good (P : P2 p) (k : Option (ZMod p)) {Pstar : P2 p}
    (hLPstar : P2.incident (P2.lineOfSlope P k) Pstar) (hne : P ≠ Pstar) :
    let w : ZMod p × ZMod p → ZMod p × ZMod p :=
      fun r => ((fermatQ p (r.1.val : ℤ) : ZMod p), (fermatQ p (r.2.val : ℤ) : ZMod p))
    ∃ ψ : ZMod p × ZMod p → ZMod p,
      (3 ≤ p → ψ ∈ rPolySpan p (p - 1)) ∧
      ∀ u₁ u₂ : ℕ,
        let r : ZMod p × ZMod p := ((u₁ : ZMod p), (u₂ : ZMod p))
        let v : ZMod p × ZMod p := (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))
        ∃ q : ℤ,
          MvPolynomial.eval (xChart P u₁ u₂) (Q_factor (P2.lineOfSlope P k) Pstar) =
            (p : ℤ) ^ (p + 1) * q ∧
          (q : ZMod p) = P2.lineOfSlopeScalar P k *
            (-slopeEval k (v.1 - (w r).1, v.2 - (w r).2) + mixedCarry k r + ψ r) := by
  intro w
  let L := P2.lineOfSlope P k
  have hLP : P2.incident L P := P2.lineOfSlope_incident P k
  have hM_notP : ¬ P2.incident (auxLine L Pstar) P := auxLine_not_incident_other hLP hLPstar hne
  let μ : ZMod p := P2.lineOfSlopeScalar P k
  have hμ_ne : μ ≠ 0 := P2.lineOfSlopeScalar_ne_zero P k
  -- Integer chart coefficients of `L` and `M = auxLine L Pstar` at `P`:
  have hLP_dvd : (p : ℤ) ∣ dot3 L.intVec P.intVec := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec P.intVec).symm
    simp only [Int.coe_castRingHom, P2.intVec_cast] at h
    rw [h]; exact hLP
  let c : ℤ := dot3 L.intVec P.intVec / (p : ℤ)
  have hc : (p : ℤ) * c = dot3 L.intVec P.intVec := Int.mul_ediv_cancel' hLP_dvd
  let a₁ : ℤ := dot3 L.intVec (P.chart).e1
  let a₂ : ℤ := dot3 L.intVec (P.chart).e2
  let m₀ : ℤ := dot3 (auxLine L Pstar).intVec P.intVec
  let m_e1 : ℤ := dot3 (auxLine L Pstar).intVec (P.chart).e1
  let m_e2 : ℤ := dot3 (auxLine L Pstar).intVec (P.chart).e2
  have hm₀_ndvd : ¬ (p : ℤ) ∣ m₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := (dot3_map (Int.castRingHom (ZMod p)) (auxLine L Pstar).intVec P.intVec).symm
    simp only [Int.coe_castRingHom, P2.intVec_cast] at h
    dsimp only [m₀]; rw [h]; exact hM_notP
  let q₀ : ℤ := (m₀ ^ (p - 1) - 1) / (p : ℤ)
  let cLPstar : ℤ := dot3 L.intVec Pstar.intVec / (p : ℤ)
  obtain ⟨α₁, α₂, β, hG⟩ := eval_G_poly_at_other_xChart (p := p) hLP hne
  -- Define `ψ_raw r` = all low-degree `r`-terms before dividing by `μ`!
  let ψ_raw : ZMod p × ZMod p → ZMod p := fun r =>
    (fermatQ p c : ZMod p) +
    (fermatQ p a₁ : ZMod p) * r.1 + (fermatQ p a₂ : ZMod p) * r.2 +
    (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ZMod p) * (c : ZMod p) ^ (p - h) *
      ((a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ^ h) -
    ((c : ZMod p) + (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) *
      ((q₀ : ZMod p) + ((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) *
        ((m_e1 : ZMod p) * r.1 + (m_e2 : ZMod p) * r.2)) -
    (cLPstar : ZMod p) * (α₁ * r.1 + α₂ * r.2 + β)
  refine ⟨fun r => μ⁻¹ * ψ_raw r, ?_, fun u₁ u₂ => ?_⟩
  · -- Show `3 ≤ p → (fun r => μ⁻¹ * ψ_raw r) ∈ rPolySpan p (p - 1)`.
    intro hp3
    have hsmul : (fun r => μ⁻¹ * ψ_raw r) = μ⁻¹ • ψ_raw := rfl
    rw [hsmul]
    refine Submodule.smul_mem _ μ⁻¹ ?_
    have hdeg1_lin : (fun r : ZMod p × ZMod p => (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ∈
        rPolySpan p 1 := by
      simpa using affine_mem_rPolySpan (p := p) (a₁ : ZMod p) (a₂ : ZMod p) 0
    have h1 : (fun r : ZMod p × ZMod p => (fermatQ p c : ZMod p) +
        (fermatQ p a₁ : ZMod p) * r.1 + (fermatQ p a₂ : ZMod p) * r.2) ∈ rPolySpan p (p - 1) := by
      have heq : (fun r : ZMod p × ZMod p => (fermatQ p c : ZMod p) +
          (fermatQ p a₁ : ZMod p) * r.1 + (fermatQ p a₂ : ZMod p) * r.2) =
          (fun r => (fermatQ p a₁ : ZMod p) * r.1 + (fermatQ p a₂ : ZMod p) * r.2 +
            (fermatQ p c : ZMod p)) := by funext r; ring
      rw [heq]
      exact rPolySpan_mono (by omega) (affine_mem_rPolySpan _ _ _)
    have h2 : (fun r : ZMod p × ZMod p => ∑ h ∈ Finset.Ioo 0 p,
        ((p.choose h / p : ℕ) : ZMod p) * (c : ZMod p) ^ (p - h) *
          ((a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ^ h) ∈ rPolySpan p (p - 1) := by
      have hsum : (fun r : ZMod p × ZMod p => ∑ h ∈ Finset.Ioo 0 p,
          ((p.choose h / p : ℕ) : ZMod p) * (c : ZMod p) ^ (p - h) *
            ((a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ^ h) =
          ∑ h ∈ Finset.Ioo 0 p, (((p.choose h / p : ℕ) : ZMod p) * (c : ZMod p) ^ (p - h)) •
            (fun r => ((a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ^ h) := by
        funext r; simp [smul_eq_mul]
      rw [hsum]
      refine Submodule.sum_mem _ (fun h hh => Submodule.smul_mem _ _ ?_)
      have hhp : h < p := (Finset.mem_Ioo.mp hh).2
      exact rPolySpan_mono (by omega) (pow_mem_rPolySpan hdeg1_lin h)
    have h3 : (fun r : ZMod p × ZMod p =>
        ((c : ZMod p) + (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) *
          ((q₀ : ZMod p) + ((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) *
            ((m_e1 : ZMod p) * r.1 + (m_e2 : ZMod p) * r.2))) ∈ rPolySpan p (p - 1) := by
      have hf1 : (fun r : ZMod p × ZMod p => (c : ZMod p) + (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ∈
          rPolySpan p 1 := by
        have heq : (fun r : ZMod p × ZMod p => (c : ZMod p) + (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) =
            (fun r => (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2 + (c : ZMod p)) := by funext r; ring
        rw [heq]; exact affine_mem_rPolySpan _ _ _
      have hf2 : (fun r : ZMod p × ZMod p =>
          (q₀ : ZMod p) + ((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) *
            ((m_e1 : ZMod p) * r.1 + (m_e2 : ZMod p) * r.2)) ∈ rPolySpan p 1 := by
        have heq : (fun r : ZMod p × ZMod p =>
            (q₀ : ZMod p) + ((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) *
              ((m_e1 : ZMod p) * r.1 + (m_e2 : ZMod p) * r.2)) =
            (fun r => (((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) * (m_e1 : ZMod p)) * r.1 +
              (((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) * (m_e2 : ZMod p)) * r.2 +
              (q₀ : ZMod p)) := by funext r; ring
        rw [heq]; exact affine_mem_rPolySpan _ _ _
      exact rPolySpan_mono (by omega : 1 + 1 ≤ p - 1) (rPolySpan_mul hf1 hf2)
    have h4 : (fun r : ZMod p × ZMod p => (cLPstar : ZMod p) * (α₁ * r.1 + α₂ * r.2 + β)) ∈
        rPolySpan p (p - 1) := by
      have heq : (fun r : ZMod p × ZMod p => (cLPstar : ZMod p) * (α₁ * r.1 + α₂ * r.2 + β)) =
          (cLPstar : ZMod p) • (fun r => α₁ * r.1 + α₂ * r.2 + β) := by funext r; simp [smul_eq_mul]
      rw [heq]
      exact Submodule.smul_mem _ _ (rPolySpan_mono (by omega) (affine_mem_rPolySpan α₁ α₂ β))
    have hψ_split : ψ_raw =
        (fun r => (fermatQ p c : ZMod p) + (fermatQ p a₁ : ZMod p) * r.1 + (fermatQ p a₂ : ZMod p) * r.2) +
        (fun r => ∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ZMod p) * (c : ZMod p) ^ (p - h) *
          ((a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) ^ h) -
        (fun r => ((c : ZMod p) + (a₁ : ZMod p) * r.1 + (a₂ : ZMod p) * r.2) *
          ((q₀ : ZMod p) + ((p - 1 : ℕ) : ZMod p) * (m₀ : ZMod p) ^ (p - 2) *
            ((m_e1 : ZMod p) * r.1 + (m_e2 : ZMod p) * r.2))) -
        (fun r => (cLPstar : ZMod p) * (α₁ * r.1 + α₂ * r.2 + β)) := rfl
    rw [hψ_split]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  · -- Evaluate `Q_factor L Pstar` at `xChart P u₁ u₂` using `good_factor_div_mod_p` + `hG`!
    dsimp only
    let R₁ : ℤ := ((u₁ % p : ℕ) : ℤ)
    let R₂ : ℤ := ((u₂ % p : ℕ) : ℤ)
    let V₁ : ℤ := ((u₁ / p : ℕ) : ℤ)
    let V₂ : ℤ := ((u₂ / p : ℕ) : ℤ)
    have hu₁_eq : (u₁ : ℤ) = R₁ + (p : ℤ) * V₁ := by
      dsimp only [R₁, V₁]; exact_mod_cast (Nat.mod_add_div u₁ p).symm
    have hu₂_eq : (u₂ : ℤ) = R₂ + (p : ℤ) * V₂ := by
      dsimp only [R₂, V₂]; exact_mod_cast (Nat.mod_add_div u₂ p).symm
    let V_tot : ℤ := a₁ * V₁ + a₂ * V₂
    let m₁ : ℤ := m_e1 * R₁ + m_e2 * R₂
    let m₂ : ℤ := m_e1 * V₁ + m_e2 * V₂
    have hLx : dot3 L.intVec (xChart P u₁ u₂) =
        (p : ℤ) * (c + a₁ * R₁ + a₂ * R₂ + (p : ℤ) * V_tot) := by
      simp only [xChart, dot3_add_right, dot3_smul_right, a₁, a₂, V_tot]
      rw [hu₁_eq, hu₂_eq]
      linear_combination -hc
    have hMx : dot3 (auxLine L Pstar).intVec (xChart P u₁ u₂) =
        m₀ + (p : ℤ) * m₁ + (p : ℤ) ^ 2 * m₂ := by
      simp only [xChart, dot3_add_right, dot3_smul_right, m₀, m_e1, m_e2, m₁, m₂]
      rw [hu₁_eq, hu₂_eq]
      ring
    have hgood := good_factor_div_mod_p (p := p) (c := c) (a₁ := a₁) (a₂ := a₂)
      (R₁ := R₁) (R₂ := R₂) (V_tot := V_tot) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) hm₀_ndvd
    obtain ⟨t_rem, ht_rem⟩ := hgood
    obtain ⟨qG, hqG_eq, hqG_mod⟩ := hG u₁ u₂
    let q_main : ℤ :=
      -V_tot +
      a₁ ^ p * fermatQ p R₁ + a₂ ^ p * fermatQ p R₂ +
      fermatQ p c + fermatQ p a₁ * R₁ + fermatQ p a₂ * R₂ +
      (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * c ^ (p - h) * (a₁ * R₁ + a₂ * R₂) ^ h) +
      (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ℤ) * (a₁ * R₁) ^ h * (a₂ * R₂) ^ (p - h)) -
      (c + (a₁ * R₁ + a₂ * R₂)) * (q₀ + ((p - 1 : ℕ) : ℤ) * m₀ ^ (p - 2) * m₁)
    refine ⟨q_main + (p : ℤ) * t_rem - cLPstar * qG, ?_, ?_⟩
    · simp only [Q_factor, map_sub, map_mul, map_pow, MvPolynomial.eval_C, eval_linForm]
      change (dot3 L.intVec (xChart P u₁ u₂)) ^ p -
          (p : ℤ) ^ (p - 1) * dot3 L.intVec (xChart P u₁ u₂) *
            (dot3 (auxLine L Pstar).intVec (xChart P u₁ u₂)) ^ (p - 1) -
          (p : ℤ) ^ p * cLPstar * MvPolynomial.eval (xChart P u₁ u₂) (G_poly L Pstar) = _
      rw [hLx, hMx, hqG_eq]
      have hpow1 : (p : ℤ) ^ (p + 2) = (p : ℤ) ^ (p + 1) * (p : ℤ) := pow_succ (p : ℤ) (p + 1)
      have hpow2 : (p : ℤ) ^ (p + 1) = (p : ℤ) ^ p * (p : ℤ) := pow_succ (p : ℤ) p
      dsimp only [q_main] at ht_rem ⊢
      linear_combination ht_rem + t_rem * hpow1 - cLPstar * qG * hpow2
    · -- Reduce `(q_main + p * t_rem - cLPstar * qG : ZMod p)`!
      have ha_mod : ((a₁ : ZMod p), (a₂ : ZMod p)) =
          (μ * (P2.canonSlope k).1, μ * (P2.canonSlope k).2) := by
        have h1 : (a₁ : ZMod p) = (P2.localSlope P L).1 := by
          have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec (P.chart).e1).symm
          simpa only [Int.coe_castRingHom, P2.intVec_cast, a₁, P2.localSlope] using h
        have h2 : (a₂ : ZMod p) = (P2.localSlope P L).2 := by
          have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec (P.chart).e2).symm
          simpa only [Int.coe_castRingHom, P2.intVec_cast, a₂, P2.localSlope] using h
        rw [h1, h2, P2.localSlope_lineOfSlope]
      have hR₁_mod : (R₁ : ZMod p) = (u₁ : ZMod p) := by simp [R₁]
      have hR₂_mod : (R₂ : ZMod p) = (u₂ : ZMod p) := by simp [R₂]
      have hR₁_val : R₁ = (((u₁ : ZMod p).val : ℕ) : ℤ) := by simp [R₁, ZMod.val_natCast]
      have hR₂_val : R₂ = (((u₂ : ZMod p).val : ℕ) : ℤ) := by simp [R₂, ZMod.val_natCast]
      -- Match the mixed-carry sum with `μ * mixedCarry k r`!
      have hmix_eq : (∑ h ∈ Finset.Ioo 0 p, ((p.choose h / p : ℕ) : ZMod p) *
          ((a₁ : ZMod p) * (u₁ : ZMod p)) ^ h * ((a₂ : ZMod p) * (u₂ : ZMod p)) ^ (p - h)) =
          μ * mixedCarry k ((u₁ : ZMod p), (u₂ : ZMod p)) := by
        rw [(Prod.mk.inj ha_mod).1, (Prod.mk.inj ha_mod).2]
        cases k with
        | none =>
          simp only [P2.canonSlope, mul_zero, zero_mul, mixedCarry, mul_zero]
          refine Finset.sum_eq_zero (fun h hh => ?_)
          have hhp : h < p := (Finset.mem_Ioo.mp hh).2
          rw [zero_pow (by omega : p - h ≠ 0), mul_zero]
        | some t =>
          simp only [P2.canonSlope, mul_one, mixedCarry, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h hh => ?_)
          have hh0 : 0 < h := (Finset.mem_Ioo.mp hh).1
          have hhp : h < p := (Finset.mem_Ioo.mp hh).2
          have hμp : μ ^ h * μ ^ (p - h) = μ := by
            rw [← pow_add, show h + (p - h) = p by omega, ZMod.pow_card]
          calc
            ((p.choose h / p : ℕ) : ZMod p) * (μ * t * (u₁ : ZMod p)) ^ h * (μ * (u₂ : ZMod p)) ^ (p - h)
                = ((p.choose h / p : ℕ) : ZMod p) * (μ ^ h * μ ^ (p - h)) *
                    (t * (u₁ : ZMod p)) ^ h * (u₂ : ZMod p) ^ (p - h) := by
                  rw [mul_assoc μ t, mul_pow, mul_pow]; ring
            _ = μ * (((p.choose h / p : ℕ) : ZMod p) * (t * (u₁ : ZMod p)) ^ h *
                  (u₂ : ZMod p) ^ (p - h)) := by rw [hμp]; ring
      -- Match `-V_tot + a₁^p * w₁ + a₂^p * w₂` with `μ * (-slopeEval k (v - w r))`!
      have hlin_eq : -((a₁ : ZMod p) * ((u₁ / p : ℕ) : ZMod p) + (a₂ : ZMod p) * ((u₂ / p : ℕ) : ZMod p)) +
          (a₁ : ZMod p) ^ p * (fermatQ p R₁ : ZMod p) + (a₂ : ZMod p) ^ p * (fermatQ p R₂ : ZMod p) =
          μ * (-slopeEval k (((u₁ / p : ℕ) : ZMod p) - (w ((u₁ : ZMod p), (u₂ : ZMod p))).1,
            ((u₂ / p : ℕ) : ZMod p) - (w ((u₁ : ZMod p), (u₂ : ZMod p))).2)) := by
        rw [ZMod.pow_card, ZMod.pow_card, (Prod.mk.inj ha_mod).1, (Prod.mk.inj ha_mod).2,
          hR₁_val, hR₂_val]
        cases k with
        | none => simp [P2.canonSlope, slopeEval, w]; ring
        | some t => simp [P2.canonSlope, slopeEval, w]; ring
      dsimp only [q_main, V_tot, m₁, V₁, V₂]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow,
        Int.cast_sum, Int.cast_natCast, hqG_mod, ZMod.natCast_self, zero_mul, add_zero,
        hR₁_mod, hR₂_mod]
      rw [hmix_eq]
      change _ = μ * _
      conv_rhs => rw [mul_add, mul_add, ← mul_assoc μ μ⁻¹, mul_inv_cancel₀ hμ_ne, one_mul]
      dsimp only [ψ_raw]
      linear_combination hlin_eq

/-- **Global Base Form `F0` (homogeneous of degree `p (p² + p + 1)`)**:
built from the `p + 1` Singer matchings `π` of `PG(2, p)`. -/
noncomputable def baseForm (π : Option (ZMod p) → Equiv.Perm (P2 p)) : MvPolynomial (Fin 3) ℤ :=
  ∑ t : Option (ZMod p), ∏ L : P2 p, Q_factor L (π t L)

lemma isHomogeneous_baseForm {π : Option (ZMod p) → Equiv.Perm (P2 p)}
    (hπ : ∀ t L, P2.incident L (π t L)) :
    (baseForm π).IsHomogeneous (p * (p ^ 2 + p + 1)) := by
  unfold baseForm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => ?_)
  have h := isHomogeneous_prod_const (Finset.univ : Finset (P2 p))
    (fun L => Q_factor L (π t L)) p (fun L _ => isHomogeneous_Q_factor (hπ t L))
  simpa [Finset.card_univ, P2.card_P2, mul_comm] using h

lemma map_baseForm_ne_zero (π : Option (ZMod p) → Equiv.Perm (P2 p)) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (baseForm π) ≠ 0 := by
  have hp0 : ((p : ℕ) : MvPolynomial (Fin 3) (ZMod p)) = 0 := by
    rw [← map_natCast MvPolynomial.C, ZMod.natCast_self, map_zero]
  have hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) (baseForm π) =
      ∏ L : P2 p, (linFormZMod L.vec) ^ p := by
    simp only [baseForm, map_sum, map_prod, map_Q_factor, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, ZMod.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      hp0, zero_add, one_mul]
  rw [hmap]
  exact Finset.prod_ne_zero_iff.mpr (fun L _ => pow_ne_zero p (linFormZMod_ne_zero (P2.vec_ne_zero L)))

/-- **Local Defect Theorem for `baseForm π`**:
At every point `P : P2 p`, there exist allowed Mahler coefficients `c : (Fin p)⁴ → ZMod p`
(supported on `IsAllowedIdx p`) such that for all `u₁, u₂ : ℕ`:
`eval (xChart P u₁ u₂) (baseForm π) = p^(p² + 2p) * q` with
`(q : ZMod p) = ∑ idx, c idx * mahlerBasis p idx (r, v)`! -/
lemma baseForm_local_defect {π : Option (ZMod p) → Equiv.Perm (P2 p)}
    (hπ_inc : ∀ t L, P2.incident L (π t L))
    (hπ_uniq : ∀ L P, P2.incident L P → ∃! t, π t L = P)
    (P : P2 p) :
    ∃ c : Fin p × Fin p × Fin p × Fin p → ZMod p,
      (∀ idx, ¬ IsAllowedIdx p idx → c idx = 0) ∧
      ∀ u₁ u₂ : ℕ,
        ∃ q : ℤ,
          MvPolynomial.eval (xChart P u₁ u₂) (baseForm π) = (p : ℤ) ^ (p ^ 2 + 2 * p) * q ∧
          (q : ZMod p) = ∑ idx : Fin p × Fin p × Fin p × Fin p,
            c idx * mahlerBasis p idx
              (((u₁ : ZMod p), (u₂ : ZMod p)), (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))) := by
  -- Bijection `matchOfSlope : Option (ZMod p) ≃ Option (ZMod p)` sending `i` to the unique `t`
  -- such that `π t (lineOfSlope P i) = P`!
  let matchOfSlope : Option (ZMod p) → Option (ZMod p) := fun i =>
    Classical.choose (hπ_uniq (P2.lineOfSlope P i) P (P2.lineOfSlope_incident P i))
  have hmatch_eq : ∀ i, π (matchOfSlope i) (P2.lineOfSlope P i) = P :=
    fun i => (Classical.choose_spec (hπ_uniq (P2.lineOfSlope P i) P (P2.lineOfSlope_incident P i))).1
  have hmatch_uniq : ∀ i t, π t (P2.lineOfSlope P i) = P → t = matchOfSlope i :=
    fun i t ht => (Classical.choose_spec (hπ_uniq (P2.lineOfSlope P i) P (P2.lineOfSlope_incident P i))).2 t ht
  have hmatch_bij : Function.Bijective matchOfSlope := by
    constructor
    · intro i₁ i₂ h
      have heq : P2.lineOfSlope P i₁ = P2.lineOfSlope P i₂ := by
        apply (π (matchOfSlope i₁)).injective
        rw [hmatch_eq i₁, h, hmatch_eq i₂]
      exact (P2.linesThroughEquiv P).injective (Subtype.ext heq)
    · intro t
      let L := (π t).symm P
      have hLP : P2.incident L P := by
        have := hπ_inc t L; simpa [L] using this
      obtain ⟨i, hi⟩ := (P2.linesThroughEquiv P).surjective ⟨L, hLP⟩
      have hLi : P2.lineOfSlope P i = L := congrArg Subtype.val hi
      refine ⟨i, (hmatch_uniq i t ?_).symm⟩
      rw [hLi]; simp [L]
  -- For each `i ≠ k`, `π (matchOfSlope i) (lineOfSlope P k) ≠ P`, so apply `eval_Q_factor_good`!
  let w : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun r => ((fermatQ p (r.1.val : ℤ) : ZMod p), (fermatQ p (r.2.val : ℤ) : ZMod p))
  have hgood_all : ∀ i k : Option (ZMod p), k ≠ i →
      ∃ ψ : ZMod p × ZMod p → ZMod p,
        (3 ≤ p → ψ ∈ rPolySpan p (p - 1)) ∧
        ∀ u₁ u₂ : ℕ,
          let r : ZMod p × ZMod p := ((u₁ : ZMod p), (u₂ : ZMod p))
          let v : ZMod p × ZMod p := (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))
          ∃ q : ℤ,
            MvPolynomial.eval (xChart P u₁ u₂)
              (Q_factor (P2.lineOfSlope P k) (π (matchOfSlope i) (P2.lineOfSlope P k))) =
              (p : ℤ) ^ (p + 1) * q ∧
            (q : ZMod p) = P2.lineOfSlopeScalar P k *
              (-slopeEval k (v.1 - (w r).1, v.2 - (w r).2) + mixedCarry k r + ψ r) := by
    intro i k hki
    have hne : P ≠ π (matchOfSlope i) (P2.lineOfSlope P k) := by
      intro heq
      have heq' : π (matchOfSlope i) (P2.lineOfSlope P i) =
          π (matchOfSlope i) (P2.lineOfSlope P k) := (hmatch_eq i).trans heq
      have hL : P2.lineOfSlope P i = P2.lineOfSlope P k := (π (matchOfSlope i)).injective heq'
      exact hki ((P2.linesThroughEquiv P).injective (Subtype.ext hL)).symm
    exact eval_Q_factor_good P k (hπ_inc (matchOfSlope i) (P2.lineOfSlope P k)) hne
  let ψ : Option (ZMod p) → Option (ZMod p) → ZMod p × ZMod p → ZMod p := fun i k =>
    if h : k ≠ i then Classical.choose (hgood_all i k h) else fun _ => 0
  have hψ_span : 3 ≤ p → ∀ i k, ψ i k ∈ rPolySpan p (p - 1) := by
    intro hp3 i k
    by_cases h : k ≠ i
    · dsimp only [ψ]; rw [dite_eq_left h]
      exact (Classical.choose_spec (hgood_all i k h)).1 hp3
    · dsimp only [ψ]; rw [dite_eq_right h]
      exact (rPolySpan p (p - 1)).zero_mem
  -- Constant prefactor `C_tot = (∏_{L ∉ linesThrough P} (L·P)) * (∏_k lineOfSlopeScalar P k)`.
  let C_out : ZMod p := ∏ L ∈ P2.linesNotThrough P, dot3 L.vec P.vec
  let C_mu : ZMod p := ∏ k : Option (ZMod p), P2.lineOfSlopeScalar P k
  let C_tot : ZMod p := C_out * C_mu
  -- Apply `local_defect_mem_allowedMahlerSubmodule` + `Submodule.smul_mem`!
  have hmem : C_tot • (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      ∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          (-slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2) +
            mixedCarry k rv.1 + ψ i k rv.1)) ∈ allowedMahlerSubmodule p :=
    Submodule.smul_mem _ C_tot (local_defect_mem_allowedMahlerSubmodule w ψ hψ_span)
  obtain ⟨c, hc0, hc_eq⟩ := exists_coeffs_of_mem_allowedMahlerSubmodule hmem
  refine ⟨c, hc0, fun u₁ u₂ => ?_⟩
  let r : ZMod p × ZMod p := ((u₁ : ZMod p), (u₂ : ZMod p))
  let v : ZMod p × ZMod p := (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))
  -- For each `i : Option (ZMod p)`, evaluate `∏ L, Q_factor L (π (matchOfSlope i) L)` on `xChart P u₁ u₂`!
  have hterm_i : ∀ i : Option (ZMod p),
      ∃ q_i : ℤ,
        (∏ L : P2 p, MvPolynomial.eval (xChart P u₁ u₂) (Q_factor L (π (matchOfSlope i) L))) =
          (p : ℤ) ^ (p ^ 2 + 2 * p) * q_i ∧
        (q_i : ZMod p) = C_tot * (slopeEval i r *
          ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
            (-slopeEval k (v.1 - (w r).1, v.2 - (w r).2) + mixedCarry k r + ψ i k r)) := by
    intro i
    -- Split `∏ L : P2 p` into `linesNotThrough P` and `linesThrough P`.
    have hsplit_L : (∏ L : P2 p, MvPolynomial.eval (xChart P u₁ u₂) (Q_factor L (π (matchOfSlope i) L))) =
        (∏ L ∈ P2.linesNotThrough P, MvPolynomial.eval (xChart P u₁ u₂) (Q_factor L (π (matchOfSlope i) L))) *
        (∏ L ∈ P2.linesThrough P, MvPolynomial.eval (xChart P u₁ u₂) (Q_factor L (π (matchOfSlope i) L))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun L => ¬ P2.incident L P)]
      congr 2; ext L; simp [P2.linesThrough]
    -- Reindex `linesThrough P` by `k : Option (ZMod p)` via `lineOfSlope P`!
    have hthru : (∏ L ∈ P2.linesThrough P, MvPolynomial.eval (xChart P u₁ u₂) (Q_factor L (π (matchOfSlope i) L))) =
        ∏ k : Option (ZMod p),
          MvPolynomial.eval (xChart P u₁ u₂)
            (Q_factor (P2.lineOfSlope P k) (π (matchOfSlope i) (P2.lineOfSlope P k))) := by
      symm
      refine Finset.prod_bij (fun k _ => P2.lineOfSlope P k) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P2.lineOfSlope_incident P k⟩
      · intro k₁ _ k₂ _ h; exact (P2.linesThroughEquiv P).injective (Subtype.ext h)
      · intro L hL
        obtain ⟨k, hk⟩ := (P2.linesThroughEquiv P).surjective ⟨L, (Finset.mem_filter.mp hL).2⟩
        exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
      · intro _ _; rfl
    -- Separate `k = i` (bad) from `k ∈ univ.erase i` (good)!
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hmatch_eq i] at hthru
    obtain ⟨q_bad, hq_bad_eq, hq_bad_mod⟩ := eval_Q_factor_bad P i u₁ u₂
    have hgood_choice : ∀ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
        ∃ q_k : ℤ,
          MvPolynomial.eval (xChart P u₁ u₂)
            (Q_factor (P2.lineOfSlope P k) (π (matchOfSlope i) (P2.lineOfSlope P k))) =
            (p : ℤ) ^ (p + 1) * q_k ∧
          (q_k : ZMod p) = P2.lineOfSlopeScalar P k *
            (-slopeEval k (v.1 - (w r).1, v.2 - (w r).2) + mixedCarry k r + ψ i k r) := by
      intro k hk
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      dsimp only [ψ]; rw [dite_eq_left hki]
      exact (Classical.choose_spec (hgood_all i k hki)).2 u₁ u₂
    choose q_g hq_g_eq hq_g_mod using hgood_choice
    let q_out : ℤ := ∏ L ∈ P2.linesNotThrough P,
      MvPolynomial.eval (xChart P u₁ u₂) (Q_factor L (π (matchOfSlope i) L))
    have hq_out_mod : (q_out : ZMod p) = C_out := by
      have hp2 : 2 ≤ p := hp.out.two_le
      dsimp only [q_out, C_out]
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl (fun L _ => ?_)
      simp only [Q_factor, map_sub, map_mul, map_pow, MvPolynomial.eval_C, eval_linForm,
        Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self,
        zero_pow (by omega : p - 1 ≠ 0), zero_pow (by omega : p ≠ 0), zero_mul, sub_zero]
      have hdot : ((dot3 L.intVec (xChart P u₁ u₂) : ℤ) : ZMod p) = dot3 L.vec P.vec := by
        simp only [xChart, dot3_add_right, dot3_smul_right, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
        have h := (dot3_map (Int.castRingHom (ZMod p)) L.intVec P.intVec).symm
        simpa only [Int.coe_castRingHom, P2.intVec_cast] using h
      rw [hdot, ZMod.pow_card]
    refine ⟨q_out * q_bad * ∏ k ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).attach,
        q_g k.1 k.2, ?_, ?_⟩
    · rw [hsplit_L, hthru, hq_bad_eq]
      have hprod_g : (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
            MvPolynomial.eval (xChart P u₁ u₂)
              (Q_factor (P2.lineOfSlope P k) (π (matchOfSlope i) (P2.lineOfSlope P k)))) =
          (p : ℤ) ^ (p * (p + 1)) *
            ∏ k ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).attach, q_g k.1 k.2 := by
        rw [← Finset.prod_attach ((Finset.univ : Finset (Option (ZMod p))).erase i)]
        rw [Finset.prod_congr rfl (fun k _ => hq_g_eq k.1 k.2), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_option, ZMod.card, Nat.add_sub_cancel, ← pow_mul,
          mul_comm (p + 1) p]
      rw [hprod_g]
      have hexp : p + p * (p + 1) = p ^ 2 + 2 * p := by ring
      have hpow : (p : ℤ) ^ p * (p : ℤ) ^ (p * (p + 1)) = (p : ℤ) ^ (p ^ 2 + 2 * p) := by
        rw [← pow_add, hexp]
      dsimp only [q_out]
      linear_combination (q_out * q_bad *
        ∏ k ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).attach, q_g k.1 k.2) * hpow
    · push_cast
      rw [hq_out_mod, hq_bad_mod]
      have hpg : (∏ k ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).attach, (q_g k.1 k.2 : ZMod p)) =
          (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, P2.lineOfSlopeScalar P k) *
          (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
            (-slopeEval k (v.1 - (w r).1, v.2 - (w r).2) + mixedCarry k r + ψ i k r)) := by
        rw [Finset.prod_congr rfl (fun k _ => hq_g_mod k.1 k.2), Finset.prod_mul_distrib,
          Finset.prod_attach (f := fun k => P2.lineOfSlopeScalar P k),
          Finset.prod_attach (f := fun k => -slopeEval k (v.1 - (w r).1, v.2 - (w r).2) +
            mixedCarry k r + ψ i k r)]
      rw [hpg]
      have hmu_eq : P2.lineOfSlopeScalar P i *
          (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, P2.lineOfSlopeScalar P k) = C_mu :=
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      dsimp only [C_tot]
      linear_combination (C_out * slopeEval i r *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          (-slopeEval k (v.1 - (w r).1, v.2 - (w r).2) + mixedCarry k r + ψ i k r)) * hmu_eq
  choose q_i hq_i_eq hq_i_mod using hterm_i
  refine ⟨∑ i : Option (ZMod p), q_i i, ?_, ?_⟩
  · simp only [baseForm, map_sum, map_prod]
    rw [← Fintype.sum_bijective matchOfSlope hmatch_bij _ _ (fun _ => rfl)]
    rw [Finset.sum_congr rfl (fun i _ => hq_i_eq i), ← Finset.mul_sum]
  · rw [Int.cast_sum, Finset.sum_congr rfl (fun i _ => hq_i_mod i), ← Finset.mul_sum]
    simpa [Pi.smul_apply, smul_eq_mul] using hc_eq r v

-- =============================================================================
-- Patched Global Ternary Form, Content Division, and Lifting to All Ranks `r ≥ 3`
-- =============================================================================

/-- **Ternary All-Prime Lower Bound (`r = 3`, all primes `p ≥ 2`)**:
There exists a homogeneous polynomial `F : MvPolynomial (Fin 3) ℤ` of degree `p (p² + p + 1)`
that is `p`-primitive (`map (Int.castRingHom (ZMod p)) F ≠ 0`) and everywhere divisible by
`p ^ ((p + 1) ^ 2)`. -/
theorem exists_ternary_p_primitive_form :
    ∃ F : MvPolynomial (Fin 3) ℤ,
      F.IsHomogeneous (p * (p ^ 2 + p + 1)) ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0 ∧
      ∀ x : Fin 3 → ℤ, (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval x F := by
  obtain ⟨π, hπ_inc, hπ_uniq⟩ := P2.exists_matching_partition (p := p)
  -- For each `P : P2 p`, extract allowed Mahler coefficients `c P` for `baseForm π` at `P`.
  have hdef : ∀ P : P2 p, ∃ c : Fin p × Fin p × Fin p × Fin p → ZMod p,
      (∀ idx, ¬ IsAllowedIdx p idx → c idx = 0) ∧
      ∀ u₁ u₂ : ℕ, ∃ q : ℤ,
        MvPolynomial.eval (xChart P u₁ u₂) (baseForm π) = (p : ℤ) ^ (p ^ 2 + 2 * p) * q ∧
        (q : ZMod p) = ∑ idx : Fin p × Fin p × Fin p × Fin p,
          c idx * mahlerBasis p idx
            (((u₁ : ZMod p), (u₂ : ZMod p)), (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))) :=
    fun P => baseForm_local_defect hπ_inc hπ_uniq P
  choose c hc0 hc_eval using hdef
  -- For each `P` and allowed `idx`, extract `κ P idx ≠ 0` from `patchPoly_on_chart_eval`.
  let κ : P2 p → Fin p × Fin p × Fin p × Fin p → ZMod p := fun P idx =>
    if h : IsAllowedIdx p idx then Classical.choose (patchPoly_on_chart_eval P h) else 1
  have hκ_ne : ∀ P idx, κ P idx ≠ 0 := by
    intro P idx
    by_cases h : IsAllowedIdx p idx
    · dsimp only [κ]; rw [dite_eq_left h]
      exact (Classical.choose_spec (patchPoly_on_chart_eval P h)).1
    · dsimp only [κ]; rw [dite_eq_right h]; exact one_ne_zero
  -- Integer patch coefficients `γ P idx := (((κ P idx)⁻¹ * c P idx).val : ℤ)` (zero if not allowed).
  let γ : P2 p → Fin p × Fin p × Fin p × Fin p → ℤ := fun P idx =>
    if IsAllowedIdx p idx then ((((κ P idx)⁻¹ * c P idx).val : ℕ) : ℤ) else 0
  let allowedSet : Finset (Fin p × Fin p × Fin p × Fin p) :=
    Finset.univ.filter (fun idx => IsAllowedIdx p idx)
  let F : MvPolynomial (Fin 3) ℤ :=
    baseForm π - ∑ P : P2 p, ∑ idx ∈ allowedSet, MvPolynomial.C (γ P idx) * patchPoly P idx
  have hdeg : F.IsHomogeneous (p * (p ^ 2 + p + 1)) := by
    refine (isHomogeneous_baseForm hπ_inc).sub ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun P _ => MvPolynomial.IsHomogeneous.sum _ _ _
      (fun idx hidx => ?_))
    have hallow : IsAllowedIdx p idx := (Finset.mem_filter.mp hidx).2
    have hc := (MvPolynomial.isHomogeneous_C (Fin 3) (γ P idx)).mul (isHomogeneous_patchPoly P hallow)
    rwa [zero_add] at hc
  refine ⟨F, hdeg, ?_, ?_⟩
  · -- Mod `p`, every patch vanishes, so `map F = map (baseForm π) ≠ 0`!
    have hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) F =
        MvPolynomial.map (Int.castRingHom (ZMod p)) (baseForm π) := by
      simp only [F, map_sub, map_sum, map_mul]
      have hzero : (∑ P : P2 p, ∑ idx ∈ allowedSet,
          MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.C (γ P idx)) *
          MvPolynomial.map (Int.castRingHom (ZMod p)) (patchPoly P idx)) = 0 := by
        refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun idx hidx => ?_))
        rw [map_patchPoly_eq_zero P (Finset.mem_filter.mp hidx).2, mul_zero]
      rw [hzero, sub_zero]
    rw [hmap]
    exact map_baseForm_ne_zero π
  · -- By `dvd_all_of_dvd_xChart`, it suffices to check `xChart R u₁ u₂` for every `R : P2 p`, `u₁, u₂ : ℕ`!
    apply dvd_all_of_dvd_xChart hdeg
    intro R u₁ u₂
    let r : ZMod p × ZMod p := ((u₁ : ZMod p), (u₂ : ZMod p))
    let v : ZMod p × ZMod p := (((u₁ / p : ℕ) : ZMod p), ((u₂ / p : ℕ) : ZMod p))
    -- Separate `P = R` from `P ≠ R` in the patch sum!
    have hevF : MvPolynomial.eval (xChart R u₁ u₂) F =
        (MvPolynomial.eval (xChart R u₁ u₂) (baseForm π) -
          ∑ idx ∈ allowedSet, γ R idx * MvPolynomial.eval (xChart R u₁ u₂) (patchPoly R idx)) -
        ∑ P ∈ (Finset.univ : Finset (P2 p)).erase R,
          ∑ idx ∈ allowedSet, γ P idx * MvPolynomial.eval (xChart R u₁ u₂) (patchPoly P idx) := by
      simp only [F, map_sub, map_sum, map_mul, MvPolynomial.eval_C]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ R)]
      ring
    rw [hevF]
    refine dvd_sub ?_ ?_
    · -- On-chart cancellation at `R`: both terms are `p^(p² + 2p)` times matching mod-`p` sums!
      obtain ⟨q₀, hq₀_eq, hq₀_mod⟩ := hc_eval R u₁ u₂
      have hpatch_R : ∀ idx ∈ allowedSet,
          ∃ q_idx : ℤ,
            MvPolynomial.eval (xChart R u₁ u₂) (patchPoly R idx) = (p : ℤ) ^ (p ^ 2 + 2 * p) * q_idx ∧
            (q_idx : ZMod p) = κ R idx * mahlerBasis p idx (r, v) := by
        intro idx hidx
        have hallow : IsAllowedIdx p idx := (Finset.mem_filter.mp hidx).2
        dsimp only [κ]; rw [dite_eq_left hallow]
        exact (Classical.choose_spec (patchPoly_on_chart_eval R hallow)).2 u₁ u₂
      choose q_idx hq_idx_eq hq_idx_mod using hpatch_R
      have hsum_patch : (∑ idx ∈ allowedSet, γ R idx * MvPolynomial.eval (xChart R u₁ u₂) (patchPoly R idx)) =
          (p : ℤ) ^ (p ^ 2 + 2 * p) *
            ∑ idx ∈ allowedSet.attach, γ R idx.1 * q_idx idx.1 idx.2 := by
        rw [← Finset.sum_attach allowedSet, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun idx _ => ?_)
        rw [hq_idx_eq idx.1 idx.2]; ring
      rw [hq₀_eq, hsum_patch, ← mul_sub, show (p + 1) ^ 2 = (p ^ 2 + 2 * p) + 1 by ring, pow_succ]
      apply mul_dvd_mul_left
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Int.cast_sub, hq₀_mod, Int.cast_sum]
      have hrhs_mod : (∑ idx ∈ allowedSet.attach, ((γ R idx.1 * q_idx idx.1 idx.2 : ℤ) : ZMod p)) =
          ∑ idx : Fin p × Fin p × Fin p × Fin p, c R idx * mahlerBasis p idx (r, v) := by
        have h1 : (∑ idx ∈ allowedSet.attach, ((γ R idx.1 * q_idx idx.1 idx.2 : ℤ) : ZMod p)) =
            ∑ idx ∈ allowedSet, c R idx * mahlerBasis p idx (r, v) := by
          rw [← Finset.sum_attach allowedSet (fun idx => c R idx * mahlerBasis p idx (r, v))]
          refine Finset.sum_congr rfl (fun idx _ => ?_)
          have hallow : IsAllowedIdx p idx.1 := (Finset.mem_filter.mp idx.2).2
          rw [Int.cast_mul, hq_idx_mod idx.1 idx.2]
          simp only [γ, hallow, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
          calc
            (κ R idx.1)⁻¹ * c R idx.1 * (κ R idx.1 * mahlerBasis p idx.1 (r, v))
                = ((κ R idx.1)⁻¹ * κ R idx.1) * (c R idx.1 * mahlerBasis p idx.1 (r, v)) := by ring
            _ = c R idx.1 * mahlerBasis p idx.1 (r, v) := by
                  rw [inv_mul_cancel₀ (hκ_ne R idx.1), one_mul]
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ allowedSet) (fun idx _ hnot => ?_)
        have hna : ¬ IsAllowedIdx p idx := fun ha =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        rw [hc0 R idx hna, zero_mul]
      rw [hrhs_mod, sub_self]
    · -- Off-chart (`P ≠ R`): every term is divisible by `p ^ ((p + 1) ^ 2)` by `patchPoly_off_chart_dvd`!
      refine Finset.dvd_sum (fun P hP => Finset.dvd_sum (fun idx hidx => ?_))
      have hPR : R ≠ P := (Finset.ne_of_mem_erase hP).symm
      exact dvd_mul_of_dvd_right (patchPoly_off_chart_dvd hPR (Finset.mem_filter.mp hidx).2 u₁ u₂) _

/-- **Main Theorem of `LowerBound.lean` (All Primes `p ≥ 2`, All Ranks `r ≥ 3`)**:
There exists a genuinely primitive integral homogeneous polynomial `F : MvPolynomial (Fin r) ℤ`
of degree `p (p² + p + 1)` whose every integer value is divisible by `p ^ ((p + 1) ^ 2)`. -/
theorem exists_primitive_form_lower_bound {r : ℕ} (hr : 3 ≤ r) :
    ∃ F : MvPolynomial (Fin r) ℤ,
      F.IsHomogeneous (p * (p ^ 2 + p + 1)) ∧
      (∀ q : ℤ, (∀ m, q ∣ F.coeff m) → IsUnit q) ∧
      ∀ x : Fin r → ℤ, (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval x F := by
  obtain ⟨F0, hdeg0, hmap0, hdvd0⟩ := exists_ternary_p_primitive_form (p := p)
  -- Step 1: Extract a witness monomial `m₀` with `¬ (p : ℤ) ∣ F0.coeff m₀`.
  have hex_m₀ : ∃ m₀ : Fin 3 →₀ ℕ, ¬ (p : ℤ) ∣ F0.coeff m₀ := by
    by_contra h
    push Not at h
    apply hmap0
    ext m
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h m)
  obtain ⟨m₀, hm₀⟩ := hex_m₀
  -- Step 2: Divide `F0` by its integer content `g = gcd { |F0.coeff m| | m ∈ F0.support }`.
  let g : ℕ := F0.support.gcd (fun m => (F0.coeff m).natAbs)
  have hm₀_supp : m₀ ∈ F0.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; exact hm₀ (by rw [h0]; exact dvd_zero _)
  have hg_dvd_m₀ : g ∣ (F0.coeff m₀).natAbs := Finset.gcd_dvd hm₀_supp
  have hg_ndvd_p : ¬ p ∣ g := by
    intro hpg
    exact hm₀ (Int.natCast_dvd.mpr (dvd_trans hpg hg_dvd_m₀))
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · exfalso; rw [h0] at hg_ndvd_p; exact hg_ndvd_p (dvd_zero p)
    · exact hpos
  have hg_dvd_all : ∀ m, (g : ℤ) ∣ F0.coeff m := by
    intro m
    by_cases hm : m ∈ F0.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _
  let F_prim : MvPolynomial (Fin 3) ℤ :=
    ∑ m ∈ F0.support, MvPolynomial.monomial m (F0.coeff m / (g : ℤ))
  have hF_prim_coeff : ∀ m, F_prim.coeff m = F0.coeff m / (g : ℤ) := by
    intro m
    simp only [F_prim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ F0.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [hne]
      · intro hnot; exact absurd hm hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.zero_ediv]
      refine Finset.sum_eq_zero (fun m' hm' => ?_)
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      simp [hne]
  have hg_mul_Fprim : MvPolynomial.C (g : ℤ) * F_prim = F0 := by
    ext m
    rw [MvPolynomial.coeff_C_mul, hF_prim_coeff]
    exact Int.mul_ediv_cancel' (hg_dvd_all m)
  have hFprim_deg : F_prim.IsHomogeneous (p * (p ^ 2 + p + 1)) := by
    intro m hm
    have hm' : F0.coeff m ≠ 0 := by
      intro h0; apply hm; rw [hF_prim_coeff, h0, Int.zero_ediv]
    exact hdeg0 hm'
  have hFprim_prim : ∀ q : ℤ, (∀ m, q ∣ F_prim.coeff m) → IsUnit q := by
    intro q hq
    have hmul_dvd : g * q.natAbs ∣ g := by
      apply Finset.dvd_gcd
      intro m _
      have h1 : (g : ℤ) * q ∣ F0.coeff m := by
        obtain ⟨k, hk⟩ := hq m
        refine ⟨k, ?_⟩
        calc
          F0.coeff m = (g : ℤ) * F_prim.coeff m := by
            rw [hF_prim_coeff]; exact (Int.mul_ediv_cancel' (hg_dvd_all m)).symm
          _ = (g : ℤ) * (q * k) := by rw [hk]
          _ = (g : ℤ) * q * k := by ring
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h2
    have hq1 : q.natAbs ∣ 1 := by
      obtain ⟨k, hk⟩ := hmul_dvd
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      linarith
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hq1)
  have hFprim_dvd : ∀ x : Fin 3 → ℤ, (p : ℤ) ^ ((p + 1) ^ 2) ∣ MvPolynomial.eval x F_prim := by
    intro x
    have h := hdvd0 x
    rw [← hg_mul_Fprim, map_mul, MvPolynomial.eval_C] at h
    have hcop : IsCoprime ((p : ℤ) ^ ((p + 1) ^ 2)) (g : ℤ) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      exact (hp_int.coprime_iff_not_dvd.mpr (fun hd => hg_ndvd_p (Int.natCast_dvd_natCast.mp hd))).pow_left
    exact hcop.dvd_of_dvd_mul_left h
  -- Step 3: Lift `F_prim` from `Fin 3` to `Fin r` via `ι := Fin.castLE hr`!
  let ι : Fin 3 → Fin r := Fin.castLE hr
  have hι_inj : Function.Injective ι := Fin.castLE_injective hr
  refine ⟨MvPolynomial.rename ι F_prim, ?_, ?_, ?_⟩
  · rw [F_prim.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun m hm => ?_)
    rw [MvPolynomial.rename_monomial]
    have hwm : (Finsupp.weight 1) (Finsupp.mapDomain ι m) = p * (p ^ 2 + p + 1) := by
      have h1 : (Finsupp.weight 1) m = p * (p ^ 2 + p + 1) :=
        hFprim_deg (MvPolynomial.mem_support_iff.mp hm)
      rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply]
      exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)
    exact MvPolynomial.isWeightedHomogeneous_monomial 1 (Finsupp.mapDomain ι m) (F_prim.coeff m) hwm
  · intro q hq
    apply hFprim_prim q
    intro m
    have h := hq (Finsupp.mapDomain ι m)
    rwa [MvPolynomial.coeff_rename_mapDomain ι hι_inj] at h
  · intro x
    rw [MvPolynomial.eval_rename]
    exact hFprim_dvd (x ∘ ι)

end Construction

end MathDiscovery.SchinzelAllPrime
