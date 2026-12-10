import MathDiscovery.FrobeniusShiftAnnihilator
import MathDiscovery.PrimePowerShiftPrecision

namespace MathDiscovery.PrimePowerShiftStaircase

open scoped BigOperators
open Finset Polynomial
open MathDiscovery.FrobeniusShiftAnnihilator
open MathDiscovery.PrimePowerShiftPrecision

/-!
# Higher-Precision Shift-Annihilator Valuation Staircase & `s`-Level Fixed Divisors

Formalizes Campaign 8 Flagship (`DISC-0034` / `CAND-0244`), extending
`MathDiscovery.PrimePowerShiftPrecision` (`DISC-0032`) to the full higher-precision
valuation staircase `v_p^{min}(d; ZMod (p ^ m))` and `s`-level binomially constrained
fixed divisors `F_{p,d}(s)`.

## Sections

1. **Part 1 — Exact Pontryagin Duality, `s = 0` Bridge & Universal Pólya Bound (`ALL primes p, ALL d, m, s`)**:
   - `HasSLevelFixedDivisor`, `HasLeSLevelFixedDivisor`, their exact equivalence
     (`hasSLevelFixedDivisor_iff_hasLeSLevelFixedDivisor`), scaling monotonicity, the exact
     `s = 0` equivalence to `DISC-0032` (`hasSLevelFixedDivisor_zero_iff`), and the universal
     Pólya upper bound `¬ HasSLevelFixedDivisor p d s (s + padicValNat p d.factorial + 1)`
     (`not_hasSLevelFixedDivisor_polya`).
   - Integer Newton interpolation & Newton Shift Reduction
     (`exists_shiftAnnihilator_iff_support_range`, valid over every commutative ring `R`
     surjected onto by `ℤ`, including every `ZMod N`; note that surjectivity of `ℤ → R`
     is necessary, as `d = 3` over `𝔽_4` admits a shift-annihilator on `𝔽_4` but none
     supported on `{0, 1, 2, 3} = 𝔽_2`).
   - Finite-ring linear system duality over `ZMod (p ^ m)` via minimum-`v_p` pivoting
     (`zmod_pow_linear_system_solvable_iff`).
   - Exact duality (`exists_shiftAnnihilator_pow_zmod_pow_iff`,
     `exists_shiftAnnihilator_pow_zmod_pow_iff_not_sLevel`), ideal structure
     (`shiftAnnihilatorTargetIdeal`, without `[DecidableEq R]`), and target ideal closure
     (`shiftAnnihilator_target_ideal_closure`).
2. **Part 2 — Leading-Digit Clamping `clampStep`, Iterated Excess `sLevelExcessRadix`, Monotonicity & Universal Saturation (`ALL bases p ≥ 2, ALL d, s`)**:
   - Three-branch clamping operator `clampStep` (`T_p`), carry-free divisibility
     (`clampStep_carryFree`, `not_dvd_choose_clampStep`), universal monotonicity in `s`
     (`sLevelExcessRadix_mono`), and exact saturation
     `sLevelExcessRadix p d s = d / p ↔ nz_p(d + 1) - 1 ≤ s` (`sLevelExcessRadix_eq_div_iff`).
3. **Part 3 — Falling-Factorial Binomial Valuation Lemma (`ALL primes p, ALL L ≥ 1, ALL a ≥ 1`)**:
   - Exact Kummer valuation `padicValNat_choose_mul_pow`, sharp uniform Stirling bound
     `padicVal_fallingFactorial_ge` (and direct binomial-valuation form
     `padicVal_fallingFactorial_ge_choose_sub_one`), and `p`-local binomial normalization
     `isBinomNormalized_p_mul_fallingFactorial`.
4. **Part 4 — Universal Saturation Upper Bound & Complete `p = 2` Valuation Staircase (`ALL d, s, m`)**:
   - Universal saturation upper bound `not_hasSLevelFixedDivisor_saturated_succ` (ALL primes `p`,
     all `nz_p(d + 1) - 1 ≤ s`).
   - Complete `p = 2` exact `s`-level fixed-divisor theorem (`binomPoly_sLevel_fixedDivisor_two_exact`)
     and complete `p = 2` valuation staircase (`exists_shiftAnnihilator_pow_zmod_two_pow_iff`) via
     the Pure `𝔽_2[X]` Vanishing Lemma (`pure_F2_vanishing_lemma`), Newton Peel-Off, and
     `ℤ_(2)`-vanishing realization (`exists_sLevel_localization_vanishing_two`), plus certified
     phase-transition and multi-step ramp staircases (`staircase_2_6_exact`, `staircase_2_12_exact`).
5. **Part 5 — General / Odd-`p` Exactness (`d < p ^ 2`), Inductive Lower Bounds & `L = 2, t = 0` Cancellation**:
   - General clamped-step inductive lower bounds (`odd_sLevel_lower_of_clamped_step`,
     `odd_sLevel_lower_of_clamped_step_factorial`, `odd_sLevel_lower_of_clamp_eq_rem`),
     unconditional `s = 1` top-digit stripping corollary (`odd_sLevel_lower_one_of_clamp_eq_rem`),
     complete exactness for ALL primes `p`, ALL `d < p ^ 2`, ALL `s`
     (`odd_sLevel_lower_lt_sq`, `binomPoly_sLevel_fixedDivisor_lt_sq_exact`),
     and `s = 1, L = 2, 1 ≤ a < b < p, t = 0` homogenized binomial cancellation
     (`odd_sLevel_lower_L2_zero_tail`, plus concrete certification `odd_sLevel_3_15_one` and
     `odd_sLevel_3_15_one_exact`).

## Scope & Proved-vs.-Open Partition

- **(a) Proved for ALL primes `p`** (and Part 2 for all bases `p ≥ 2`):
  - Exact Pontryagin duality, `s = 0` bridge (`hasSLevelFixedDivisor_zero_iff`), universal Pólya
    upper bound (`not_hasSLevelFixedDivisor_polya`), target ideal closure (Part 1).
  - Clamping operator `T_p`, monotonicity in `s` (`sLevelExcessRadix_mono`), and exact saturation
    at `nz_p(d + 1) - 1 ≤ s` (`sLevelExcessRadix_eq_div_iff`) (Part 2).
  - Exact upper bound throughout the universal saturation regime `nz_p(d + 1) - 1 ≤ s`
    (`not_hasSLevelFixedDivisor_saturated_succ`).
  - Falling-factorial valuation lemma (`padicVal_fallingFactorial_ge`,
    `padicVal_fallingFactorial_ge_choose_sub_one`) and `p`-local binomial normalization
    (`isBinomNormalized_p_mul_fallingFactorial`) (Part 3).
  - Complete exactness for ALL `d < p ^ 2` and ALL `s : ℕ`
    (`binomPoly_sLevel_fixedDivisor_lt_sq_exact`), conditional clamped-step lower bounds
    (`odd_sLevel_lower_of_clamped_step`, `odd_sLevel_lower_of_clamp_eq_rem`), unconditional
    `s = 1` lower bound for all `b ≤ a` / `L = 1` (`odd_sLevel_lower_one_of_clamp_eq_rem`),
    unconditional `s = 1` lower bound for `L = 2, 1 ≤ a < b < p, t = 0`
    (`odd_sLevel_lower_L2_zero_tail`), and concrete certification at `(p = 3, d = 15, s = 1)`
    (`odd_sLevel_3_15_one`, `odd_sLevel_3_15_one_exact`) (Part 5).
- **(b) Proved completely for `p = 2`**:
  - Full exact `s`-level fixed-divisor formula (`binomPoly_sLevel_fixedDivisor_two_exact`) and
    complete valuation staircase (`exists_shiftAnnihilator_pow_zmod_two_pow_iff`) for ALL
    `d, s, m, v` (`v < m`), plus concrete staircase certifications `staircase_2_6_exact` and
    `staircase_2_12_exact` (Part 4).
- **(c) Explicitly Open Conjectures for General Odd Primes `p`**:
  The full staircase formula `F_{p,d}(s) = sLevelPrecisionExp p d s` has been verified
  computationally with 0/5,361 errors across `p ∈ {2, 3, 5, 7}` (including critical `L = 2, t > 0`
  and `L = 3, b > a` cases), but the following general odd-`p` regimes remain **OPEN**:
  1. **Non-saturated odd-`p` upper bound:** `¬ HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s + 1)`
     for odd primes `p` and strictly intermediate non-saturated levels `1 ≤ s < nz_p(d + 1) - 1`
     (note `s = 0` is proved by `hasSLevelFixedDivisor_zero_iff` / `DISC-0032` and all saturated
     `s ≥ nz_p(d + 1) - 1` are proved by `not_hasSLevelFixedDivisor_saturated_succ`).
  2. **Remaining odd-`p` lower bounds:** `HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s)`
     for:
     - `L = 2, b > a, t > 0` at `s = 1` (e.g. `p = 3, d = 16 = (121)_3, s = 1`),
     - `L ≥ 3, b > a` (e.g. `p = 3, d = 45 = (1200)_3`), and
     - multi-step `s ≥ 2` chains that enter those regimes (e.g. `p = 3, d = 43 = (1121)_3` at
       `s = 2`, which satisfies `a = b = 1` at the top digit but clamps to `16 = (121)_3` at `s = 1`).

## Prior Art & Literature Attribution

Situates this module relative to fixed divisors, integer-valued / null polynomials modulo `p ^ m`,
`p`-adic valuations of Stirling numbers of the first kind, and catalytic shift-annihilators:

- **Fixed divisors, integer-valued & null polynomials mod `p ^ m`:**
  **K. Hensel (1896)**, *J. Reine Angew. Math.* 116:350–356;
  **G. Pólya (1915)**, *Rend. Circ. Mat. Palermo* 40:1–16;
  **A. Ostrowski (1919)**, *J. Reine Angew. Math.* 149:117–124;
  **A. J. Kempner (1921)**, *Trans. Amer. Math. Soc.* 22:240–288;
  **L. Carlitz (1964)**, *Acta Arith.* 9:67–78;
  **D. Singmaster (1974)**, *J. Number Theory* 6:345–352;
  **M. Bhargava (1997)**, *J. Reine Angew. Math.* 490:101–127;
  **P.-J. Cahen & J.-L. Chabert (1997)**, *Integer-Valued Polynomials*, Math. Surveys Monogr. 48;
  **S. Frisch (1999)**, *Lect. Notes Pure Appl. Math.* 205:323–336;
  **A. Schinzel (2012, 2014)**, *Funct. Approx. Comment. Math.* 46:139–144 & *Math. Scand.* 114:161–172;
  **S. Prasad, K. Rajkumar & A. S. Reddy (2019)**, *Confluentes Math.* 11(1):29–52.
- **`p`-adic valuations of Stirling numbers of the first kind (adjacent to Part 3):**
  **T. Lengyel (2015)**, *J. Number Theory* 148:73–94;
  **P. Leonetti & C. Sanna (2017)**, *Acta Math. Hungar.* 151:217–231;
  **T. Komatsu & P. T. Young (2017)**, *J. Number Theory* 177:20–27;
  **A. Adelberg (2018)**, *J. Number Theory* 191:297–311;
  **M. Qiu & S. Hong (2018)**, `arXiv:1812.04539`;
  **S. Hong & M. Qiu (2019)**, `arXiv:1908.05594`.
- **Catalytic shift-annihilator chain & internal dependencies:**
  **A. S. Donahue (2026)**, `catalytic-register-frontiers`, Zenodo `10.5281/zenodo.24517198`;
  internal `DISC-0029` (`MathDiscovery.FrobeniusShiftAnnihilator`),
  `DISC-0032` (`MathDiscovery.PrimePowerShiftPrecision`, Open Problem 1 resolved completely here
  for `p = 2` and partially for odd `p`), and
  `DISC-0033` / `CAND-0243` (shared Stirling–binomial saturation threshold `nz_p(d + 1) - 1`).
- **OEIS Status (checked 2026-12-09):** `r_2(d, 1)`, `Delta_2(d, 1)`, `T_3(d)`, `r_3(d, 1)`,
  and `Delta_3(d, 1)` are all absent from the OEIS.

## Calibrated Novelty (`MASTERPLAN.md §12`)

- **Part 1 (Pontryagin duality, Newton shift reduction, `s = 0` & Pólya bounds):** `N1–N2`
  (classical SNF / Newton interpolation `N1`, exact `s`-level fixed-divisor duality `N2`).
- **Part 2 (`clampStep` `T_p`, `sLevelExcessRadix`, universal saturation at `nz_p(d + 1) - 1`):** `N2–N3`.
- **Part 3 (`padicValNat_choose_mul_pow` classical Kummer `N1`; sharp uniform bound
  `padicVal_fallingFactorial_ge` & `isBinomNormalized_p_mul_fallingFactorial`):** `N2`.
- **Part 4 (Complete `p = 2` valuation staircase via `pure_F2_vanishing_lemma`, Newton Peel-Off,
  and `ℤ_(2)`-vanishing realization, plus `(2, 6)` & `(2, 12)` staircase certifications):** `N3`.
- **Part 5 (Odd-`p` lower bounds, exact `d < p ^ 2` & saturated upper bounds, `homogenized_binom_cancel`
  & `odd_sLevel_lower_L2_zero_tail`):** `N2–N3`.
- **Overall (`DISC-0034` / `CAND-0244`):** **`N3`** (**`N4` strictly withheld** pending independent
  human specialist review).
-/

/-! ## Section 1 (Part 1): Exact Pontryagin Duality (`ALL primes p, ALL d, m, s`) -/

/-- Exact `s`-level fixed-divisor predicate: there exists an integer coefficient vector `c`
whose leading coefficient `c d` has exact `p`-adic valuation `s` (`p^s ∣ c d` and `¬ p^(s+1) ∣ c d`)
such that `p^M` divides `∑ k ≤ d, d.choose k * c k * x^k` for all `x : ℤ`. -/
def HasSLevelFixedDivisor (p d s M : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, ¬ (p : ℤ) ^ (s + 1) ∣ c d ∧ (p : ℤ) ^ s ∣ c d ∧
    ∀ x : ℤ, (p : ℤ) ^ M ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k

/-- Bounded `≤ s`-level fixed-divisor predicate: drops the lower valuation condition `p^s ∣ c d`. -/
def HasLeSLevelFixedDivisor (p d s M : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, ¬ (p : ℤ) ^ (s + 1) ∣ c d ∧
    ∀ x : ℤ, (p : ℤ) ^ M ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k

/-- Downward monotonicity in the modulus exponent `M`. -/
theorem hasSLevelFixedDivisor_mono_M {p d s M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (h : HasSLevelFixedDivisor p d s M₂) : HasSLevelFixedDivisor p d s M₁ := by
  rcases h with ⟨c, hnd, hd, hdiv⟩
  exact ⟨c, hnd, hd, fun x => dvd_trans (pow_dvd_pow (p : ℤ) hM) (hdiv x)⟩

/-- Scaling `c ↦ p * c` advances both level `s` and modulus exponent `M` by `1`. -/
theorem hasSLevelFixedDivisor_succ_succ {p d s M : ℕ} [hp : Fact p.Prime]
    (h : HasSLevelFixedDivisor p d s M) : HasSLevelFixedDivisor p d (s + 1) (M + 1) := by
  rcases h with ⟨c, hnd, hd, hdiv⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨fun k => (p : ℤ) * c k, ?_, ?_, ?_⟩
  · intro hdvd
    rw [pow_succ'] at hdvd
    exact hnd ((mul_dvd_mul_iff_left hp0).1 hdvd)
  · rw [pow_succ']
    exact mul_dvd_mul_left (p : ℤ) hd
  · intro x
    have hsum : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * ((p : ℤ) * c k) * x ^ k =
        (p : ℤ) * ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, pow_succ']
    exact mul_dvd_mul_left (p : ℤ) (hdiv x)

/-- Exact equivalence between exact `s`-level and bounded `≤ s`-level fixed divisors:
multiplying `c` by `p^(s - v_p(c d))` lifts any `≤ s`-level witness to exact level `s`. -/
theorem hasSLevelFixedDivisor_iff_hasLeSLevelFixedDivisor {p d s M : ℕ} [hp : Fact p.Prime] :
    HasSLevelFixedDivisor p d s M ↔ HasLeSLevelFixedDivisor p d s M := by
  constructor
  · rintro ⟨c, hnd, _, hdiv⟩
    exact ⟨c, hnd, hdiv⟩
  · rintro ⟨c, hnd, hdiv⟩
    have hcd_ne : c d ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
    have habs_ne : (c d).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hcd_ne
    set t := multiplicity p (c d).natAbs
    have ht_dvd_nat : p ^ t ∣ (c d).natAbs :=
      (multiplicity_dvd_iff t (c d).natAbs).2 (Or.inr le_rfl)
    have ht_dvd : (p : ℤ) ^ t ∣ c d := by
      have h1 : ((p ^ t : ℕ) : ℤ) ∣ ((c d).natAbs : ℤ) := by exact_mod_cast ht_dvd_nat
      simpa only [Nat.cast_pow, Int.dvd_natAbs] using h1
    have ht1_not_dvd : ¬ (p : ℤ) ^ (t + 1) ∣ c d := by
      intro hdvd
      have h1 : ((p ^ (t + 1) : ℕ) : ℤ) ∣ ((c d).natAbs : ℤ) := by
        simpa only [Nat.cast_pow, Int.dvd_natAbs] using hdvd
      have hnat : p ^ (t + 1) ∣ (c d).natAbs := by exact_mod_cast h1
      rcases (multiplicity_dvd_iff (t + 1) (c d).natAbs).1 hnat with h0 | hle
      · exact habs_ne h0
      · omega
    have ht_le : t ≤ s := by
      by_contra hgt
      push Not at hgt
      exact hnd (dvd_trans (pow_dvd_pow (p : ℤ) hgt) ht_dvd)
    have hpow_ne : (p : ℤ) ^ (s - t) ≠ 0 :=
      pow_ne_zero (s - t) (by exact_mod_cast hp.out.ne_zero)
    refine ⟨fun k => (p : ℤ) ^ (s - t) * c k, ?_, ?_, ?_⟩
    · intro hdvd
      have hpow : (p : ℤ) ^ (s + 1) = (p : ℤ) ^ (s - t) * (p : ℤ) ^ (t + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow] at hdvd
      exact ht1_not_dvd ((mul_dvd_mul_iff_left hpow_ne).1 hdvd)
    · have hpow : (p : ℤ) ^ s = (p : ℤ) ^ (s - t) * (p : ℤ) ^ t := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      exact mul_dvd_mul_left _ ht_dvd
    · intro x
      have hsum : ∑ k ∈ Finset.range (d + 1),
            (d.choose k : ℤ) * ((p : ℤ) ^ (s - t) * c k) * x ^ k =
          (p : ℤ) ^ (s - t) * ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      exact dvd_mul_of_dvd_right (hdiv x) _

/-- Exact `s = 0` equivalence bridging `HasSLevelFixedDivisor` (`¬ p ∣ c d`) to `DISC-0032`
(`binomPoly_fixedDivisor_padic_exact`, `c d = 1`) via multiplicative inversion modulo `p ^ M`. -/
theorem hasSLevelFixedDivisor_zero_iff {p d M : ℕ} [hp : Fact p.Prime] :
    HasSLevelFixedDivisor p d 0 M ↔ M ≤ shiftPrecisionExp p d := by
  constructor
  · rintro ⟨c, hnd, _, hdiv⟩
    by_contra hgt
    push Not at hgt
    set E := shiftPrecisionExp p d
    have hE1_le : E + 1 ≤ M := hgt
    have hnot_p_cd : ¬ p ∣ (c d).natAbs := by
      intro hdvd
      apply hnd
      rw [pow_one]
      have h1 : ((p : ℕ) : ℤ) ∣ ((c d).natAbs : ℤ) := by exact_mod_cast hdvd
      simpa only [Int.dvd_natAbs] using h1
    have hcop_pow : Nat.Coprime (p ^ (E + 1)) (c d).natAbs :=
      (hp.out.coprime_iff_not_dvd.2 hnot_p_cd).pow_left (E + 1)
    have hgcd1 : Int.gcd ((p : ℤ) ^ (E + 1)) (c d) = 1 := by
      change Nat.gcd ((p : ℤ) ^ (E + 1)).natAbs (c d).natAbs = 1
      have habs : ((p : ℤ) ^ (E + 1)).natAbs = p ^ (E + 1) := by
        rw [Int.natAbs_pow, Int.natAbs_natCast]
      rw [habs]
      exact hcop_pow
    have hbez : (1 : ℤ) = (p : ℤ) ^ (E + 1) * Int.gcdA ((p : ℤ) ^ (E + 1)) (c d) +
        c d * Int.gcdB ((p : ℤ) ^ (E + 1)) (c d) := by
      have h := Int.gcd_eq_gcd_ab ((p : ℤ) ^ (E + 1)) (c d)
      rw [hgcd1, Nat.cast_one] at h
      exact h
    set v := Int.gcdA ((p : ℤ) ^ (E + 1)) (c d)
    set u := Int.gcdB ((p : ℤ) ^ (E + 1)) (c d)
    let c' : ℕ → ℤ := fun k => if k = d then 1 else u * c k
    have hc'd : c' d = 1 := by simp [c']
    obtain ⟨x, hx⟩ := (binomPoly_fixedDivisor_padic_exact (p := p) (d := d)).2 c' hc'd
    apply hx
    have hsum_eq : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c' k * x ^ k =
        u * (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) +
          (p : ℤ) ^ (E + 1) * (v * x ^ d) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hlow : ∑ k ∈ Finset.range d, (d.choose k : ℤ) * c' k * x ^ k =
          ∑ k ∈ Finset.range d, u * ((d.choose k : ℤ) * c k * x ^ k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ d := ne_of_lt (Finset.mem_range.1 hk)
        simp only [c', hne, ↓reduceIte]
        ring
      rw [hlow, hc'd, Nat.choose_self, Nat.cast_one, one_mul, one_mul, one_mul]
      have h1 : (1 : ℤ) - u * c d = (p : ℤ) ^ (E + 1) * v := by linarith
      calc (∑ k ∈ Finset.range d, u * ((d.choose k : ℤ) * c k * x ^ k)) + x ^ d
          = (∑ k ∈ Finset.range d, u * ((d.choose k : ℤ) * c k * x ^ k)) +
              u * (c d * x ^ d) + ((1 : ℤ) - u * c d) * x ^ d := by ring
        _ = (∑ k ∈ Finset.range d, u * ((d.choose k : ℤ) * c k * x ^ k)) +
              u * (c d * x ^ d) + ((p : ℤ) ^ (E + 1) * v) * x ^ d := by rw [h1]
        _ = (∑ k ∈ Finset.range d, u * ((d.choose k : ℤ) * c k * x ^ k)) +
              u * (c d * x ^ d) + (p : ℤ) ^ (E + 1) * (v * x ^ d) := by ring
    rw [hsum_eq]
    have hdivE1 : (p : ℤ) ^ (E + 1) ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k :=
      dvd_trans (pow_dvd_pow (p : ℤ) hE1_le) (hdiv x)
    exact dvd_add (dvd_mul_of_dvd_right hdivE1 u) (dvd_mul_right _ _)
  · intro hM
    obtain ⟨c, hcd, hdiv⟩ := (binomPoly_fixedDivisor_padic_exact (p := p) (d := d)).1
    refine hasSLevelFixedDivisor_mono_M hM ⟨c, ?_, by simp, hdiv⟩
    rw [hcd, pow_one]
    exact fun h => hp.out.not_dvd_one (by exact_mod_cast h)

/-- **Universal Pólya Upper Bound (`ALL primes p, ALL d, s : ℕ`)**:
Taking the `d`-th forward difference `Δ^d F = d! * c d` shows that no `s`-level binomially
constrained integer polynomial has fixed-divisor exponent `s + v_p(d!) + 1`. -/
theorem not_hasSLevelFixedDivisor_polya {p d s : ℕ} [hp : Fact p.Prime] :
    ¬ HasSLevelFixedDivisor p d s (s + padicValNat p d.factorial + 1) := by
  rintro ⟨c, hnd, _, hdiv⟩
  set v := padicValNat p d.factorial
  have hS_dvd : (p : ℤ) ^ (s + v + 1) ∣
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) *
        (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (j : ℤ) ^ k) :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdiv (j : ℤ)) _
  have hS_eq : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) *
        (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (j : ℤ) ^ k) =
      c d * (d.factorial : ℤ) := by
    have hswap : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) *
          (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (j : ℤ) ^ k) =
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * fwdDiffPow k d := by
      have h1 : ∀ j ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) *
            (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (j : ℤ) ^ k) =
          ∑ k ∈ Finset.range (d + 1),
            ((d.choose k : ℤ) * c k) * ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * (j : ℤ) ^ k) := by
        intro j _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [hswap, Finset.sum_eq_single d]
    · rw [Nat.choose_self, Nat.cast_one, one_mul, fwdDiffPow_self]
    · intro k hk hkd
      have hlt : k < d := by have := Finset.mem_range.1 hk; omega
      rw [fwdDiffPow_eq_zero_of_lt hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) hnot
  rw [hS_eq] at hS_dvd
  have hcd_ne : c d ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
  have habs_ne : (c d).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hcd_ne
  have hnat_dvd : p ^ (s + v + 1) ∣ (c d).natAbs * d.factorial := by
    have h1 : ((p ^ (s + v + 1) : ℕ) : ℤ) ∣ (((c d * (d.factorial : ℤ)).natAbs : ℕ) : ℤ) := by
      rw [Int.dvd_natAbs]
      simpa only [Nat.cast_pow] using hS_dvd
    have h2 : p ^ (s + v + 1) ∣ (c d * (d.factorial : ℤ)).natAbs := by exact_mod_cast h1
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h2
  have hmult : s + v + 1 ≤ multiplicity p ((c d).natAbs * d.factorial) := by
    rcases (multiplicity_dvd_iff _ _).1 hnat_dvd with h0 | hle
    · exact absurd h0 (mul_ne_zero habs_ne (Nat.factorial_ne_zero d))
    · exact hle
  rw [Nat.multiplicity_mul habs_ne (Nat.factorial_ne_zero d)] at hmult
  have hv_eq : multiplicity p d.factorial = v := (Nat.padicValNat_def (p := p)).symm
  have hs1_le : s + 1 ≤ multiplicity p (c d).natAbs := by omega
  have hnat_cd : p ^ (s + 1) ∣ (c d).natAbs :=
    (multiplicity_dvd_iff _ _).2 (Or.inr hs1_le)
  have hz_cd : (p : ℤ) ^ (s + 1) ∣ c d := by
    have h1 : ((p ^ (s + 1) : ℕ) : ℤ) ∣ ((c d).natAbs : ℤ) := by exact_mod_cast hnat_cd
    simpa only [Nat.cast_pow, Int.dvd_natAbs] using h1
  exact hnd hz_cd

/-! ### Integer Newton Interpolation & Newton Shift Reduction -/

/-- For every `N : ℕ` and `x : ℤ`, `N!` divides `∏ n < N, (x - n)` in `ℤ`. -/
private lemma factorial_dvd_prod_int_sub (N : ℕ) (x : ℤ) :
    (N.factorial : ℤ) ∣ ∏ n ∈ Finset.range N, (x - (n : ℤ)) := by
  by_cases hx_ge : (N : ℤ) ≤ x
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg N) hx_ge)
    subst hm
    have hNm : N ≤ m := Int.ofNat_le.1 hx_ge
    have hprod : ∏ n ∈ Finset.range N, ((m : ℤ) - (n : ℤ)) = (m.descFactorial N : ℤ) := by
      clear hx_ge
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
          Nat.cast_sub (by omega : k ≤ m), mul_comm]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact dvd_mul_right _ _
  · by_cases hx_nn : 0 ≤ x
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hx_nn
      subst hm
      have hm_lt : m < N := by omega
      have h0 : ∏ n ∈ Finset.range N, ((m : ℤ) - (n : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 hm_lt) (sub_self _)
      rw [h0]
      exact dvd_zero _
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x - 1 by omega)
      have hx_eq : x = -((m : ℤ) + 1) := by omega
      rw [hx_eq]
      have hprod : ∏ n ∈ Finset.range N, (-((m : ℤ) + 1) - (n : ℤ)) =
          (-1 : ℤ) ^ N * ((m + N).descFactorial N : ℤ) := by
        clear hx_ge hx_nn hm hx_eq x
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, pow_succ]
          have hdesc : (m + (k + 1)).descFactorial (k + 1) = (m + k + 1) * (m + k).descFactorial k := by
            have h1 : m + (k + 1) = (m + k) + 1 := by omega
            rw [h1, Nat.succ_descFactorial_succ]
          rw [hdesc, Nat.cast_mul]
          push_cast
          ring
      rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Integer binomial coefficient `(t : ℤ).choose i = (∏ m < i, (t - m)) / i!`. -/
private def zchoose (t : ℤ) (i : ℕ) : ℤ :=
  (∏ m ∈ Finset.range i, (t - (m : ℤ))) / (i.factorial : ℤ)

private lemma zchoose_mul_factorial (t : ℤ) (i : ℕ) :
    zchoose t i * (i.factorial : ℤ) = ∏ m ∈ Finset.range i, (t - (m : ℤ)) :=
  Int.ediv_mul_cancel (factorial_dvd_prod_int_sub i t)

private lemma zchoose_natCast (n i : ℕ) : zchoose (n : ℤ) i = (n.choose i : ℤ) := by
  have hfac_ne : (i.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  apply mul_right_cancel₀ hfac_ne
  rw [zchoose_mul_factorial]
  by_cases hi : i ≤ n
  · clear hfac_ne
    have hprod : ∏ m ∈ Finset.range i, ((n : ℤ) - (m : ℤ)) = (n.descFactorial i : ℤ) := by
      induction i with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
          Nat.cast_sub (by omega : k ≤ n), mul_comm]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  · push Not at hi
    rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hi) (sub_self _)

/-- Binomial inversion identity on `fwdDiffPow`:
`∑ i ≤ t, (t.choose i) * fwdDiffPow k i = t ^ k`. -/
private lemma sum_choose_mul_fwdDiffPow (t k : ℕ) :
    ∑ i ∈ Finset.range (t + 1), (t.choose i : ℤ) * fwdDiffPow k i = (t : ℤ) ^ k := by
  unfold fwdDiffPow
  have h1 : ∀ i ∈ Finset.range (t + 1),
      (t.choose i : ℤ) * ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (j : ℤ) ^ k =
      ∑ j ∈ Finset.range (t + 1),
        if j ≤ i then (t.choose i : ℤ) * (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (j : ℤ) ^ k else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (t + 1)).filter (fun j => j ≤ i) = Finset.range (i + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro i hi hit
      rw [Finset.mem_range] at hi
      have : ¬ t ≤ i := by omega
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) hnot
  · intro j hj hjt
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (t + 1)).filter (fun i => j ≤ i) = Finset.Icc j t := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    have hbij : ∑ i ∈ Finset.Icc j t, (t.choose i : ℤ) * (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (j : ℤ) ^ k =
        (t.choose j : ℤ) * (j : ℤ) ^ k * ∑ m ∈ Finset.range (t - j + 1),
          ((-1 : ℤ) ^ m * ((t - j).choose m : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro m hm; exact ⟨j + m, by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        have hch : t.choose i * i.choose j = t.choose j * (t - j).choose (i - j) :=
          Nat.choose_mul hi.1
        have hchZ : (t.choose i : ℤ) * (i.choose j : ℤ) =
            (t.choose j : ℤ) * ((t - j).choose (i - j) : ℤ) := by exact_mod_cast hch
        calc (t.choose i : ℤ) * (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (j : ℤ) ^ k
            = ((t.choose i : ℤ) * (i.choose j : ℤ)) * (-1 : ℤ) ^ (i - j) * (j : ℤ) ^ k := by ring
          _ = ((t.choose j : ℤ) * ((t - j).choose (i - j) : ℤ)) * (-1 : ℤ) ^ (i - j) * (j : ℤ) ^ k := by
              rw [hchZ]
          _ = (t.choose j : ℤ) * (j : ℤ) ^ k * ((-1 : ℤ) ^ (i - j) * ((t - j).choose (i - j) : ℤ)) := by
              ring
    rw [hbij]
    have hbin : ∑ m ∈ Finset.range (t - j + 1), (-1 : ℤ) ^ m * ((t - j).choose m : ℤ) = 0 := by
      have h := add_pow (-1 : ℤ) (1 : ℤ) (t - j)
      have hne : t - j ≠ 0 := by omega
      simp only [neg_add_cancel, zero_pow hne, one_pow, mul_one] at h
      exact h.symm
    rw [hbin, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) hnot

/-- Integer Newton interpolation weights `newtonCoeff d t j` satisfying
`t ^ k = ∑ j ≤ d, newtonCoeff d t j * j ^ k` for all `t : ℤ` and `k ≤ d`. -/
private def newtonCoeff (d : ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc j d, zchoose t i * (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ)

/-- Integer polynomial Newton interpolation identity:
for all `d : ℕ`, `t : ℤ`, and `k ≤ d`, `t ^ k = ∑ j ≤ d, newtonCoeff d t j * j ^ k`. -/
private lemma int_pow_eq_sum_newton {d k : ℕ} (hk : k ≤ d) (t : ℤ) :
    t ^ k = ∑ j ∈ Finset.range (d + 1), newtonCoeff d t j * (j : ℤ) ^ k := by
  -- First prove `t ^ k = ∑ i ≤ d, zchoose t i * fwdDiffPow k i` via polynomial identity in `ℚ[X]`.
  have hQ_zero : (Polynomial.X : Polynomial ℚ) ^ k -
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
          ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ)) = 0 := by
    set Q : Polynomial ℚ := (Polynomial.X : Polynomial ℚ) ^ k -
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
          ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))
    have hdeg_sum : (∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
          ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hprod_deg : (∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).natDegree ≤ i := by
        have h1 := Polynomial.natDegree_prod_le (Finset.range i) (fun m => Polynomial.X - Polynomial.C (m : ℚ))
        simpa only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one] using h1
      calc (Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
              ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).natDegree
          ≤ (Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ))).natDegree +
              (∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).natDegree :=
            Polynomial.natDegree_mul_le
        _ = (∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).natDegree := by simp
        _ ≤ i := hprod_deg
        _ ≤ d := by omega
    have hdegQ : Q.natDegree ≤ d := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_X_pow]
      exact max_le hk hdeg_sum
    have hevalQ : ∀ n ∈ Finset.range (d + 1), Q.eval (n : ℚ) = 0 := by
      intro n hn
      rw [Finset.mem_range] at hn
      dsimp only [Q]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        show Polynomial.eval (n : ℚ) (∑ i ∈ Finset.range (d + 1),
            Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
              ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))) =
          ∑ i ∈ Finset.range (d + 1),
            (Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
              ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).eval (n : ℚ) from
          map_sum (Polynomial.evalRingHom (n : ℚ)) _ _]
      have hterm : ∀ i ∈ Finset.range (d + 1),
          (Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
            ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).eval (n : ℚ) =
          if i ≤ n then ((n.choose i : ℤ) * fwdDiffPow k i : ℤ) else 0 := by
        intro i _
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hpeq : ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ)).eval (n : ℚ) =
            ((zchoose (n : ℤ) i * (i.factorial : ℤ) : ℤ) : ℚ) := by
          rw [zchoose_mul_factorial, Int.cast_prod]
          refine Finset.prod_congr rfl fun m _ => by simp
        rw [hpeq, zchoose_natCast]
        have hfac_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
        push_cast
        have hsimp : (fwdDiffPow k i : ℚ) / (i.factorial : ℚ) * ((n.choose i : ℚ) * (i.factorial : ℚ)) =
            (n.choose i : ℚ) * (fwdDiffPow k i : ℚ) := by
          field_simp
        rw [hsimp]
        split_ifs with hin
        · rfl
        · push Not at hin
          rw [Nat.choose_eq_zero_of_lt hin]
          simp
      rw [Finset.sum_congr rfl hterm, ← Int.cast_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range (d + 1)).filter (fun i => i ≤ n) = Finset.range (n + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, sum_choose_mul_fwdDiffPow]
      push_cast
      ring
    by_contra hQne
    have hroots : ∀ n ∈ Finset.range (d + 1), (n : ℚ) ∈ Q.roots := fun n hn =>
      (Polynomial.mem_roots hQne).2 (hevalQ n hn)
    have hcard_le : ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).card ≤ Q.roots.card := by
      have hsub : ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).val ≤ Q.roots := by
        rw [Multiset.le_iff_subset ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).nodup]
        intro x hx
        rcases Finset.mem_image.1 (Finset.mem_def.2 hx) with ⟨n, hn, rfl⟩
        exact hroots n hn
      exact Multiset.card_le_card hsub
    have himg_card : ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).card = d + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hdeg_ge := Polynomial.card_roots' Q
    omega
  have hev := congr_arg (Polynomial.eval (t : ℚ)) hQ_zero
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
    show Polynomial.eval (t : ℚ) (∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
          ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))) =
      ∑ i ∈ Finset.range (d + 1),
        (Polynomial.C ((fwdDiffPow k i : ℚ) / (i.factorial : ℚ)) *
          ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ))).eval (t : ℚ) from
      map_sum (Polynomial.evalRingHom (t : ℚ)) _ _,
    sub_eq_zero] at hev
  have hQ_eq : ((t ^ k : ℤ) : ℚ) = ((∑ i ∈ Finset.range (d + 1), zchoose t i * fwdDiffPow k i : ℤ) : ℚ) := by
    push_cast
    rw [hev]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hpeq : ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C (m : ℚ)).eval (t : ℚ) =
        ((zchoose t i * (i.factorial : ℤ) : ℤ) : ℚ) := by
      rw [zchoose_mul_factorial, Int.cast_prod]
      refine Finset.prod_congr rfl fun m _ => by simp
    rw [hpeq]
    have hfac_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
    push_cast
    field_simp
  have hZ_eq : t ^ k = ∑ i ∈ Finset.range (d + 1), zchoose t i * fwdDiffPow k i :=
    Int.cast_injective hQ_eq
  rw [hZ_eq]
  -- Swap sums over `i ∈ range (d + 1)` and `j ≤ i`
  unfold fwdDiffPow newtonCoeff
  have h1 : ∀ i ∈ Finset.range (d + 1),
      zchoose t i * ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (j : ℤ) ^ k =
      ∑ j ∈ Finset.range (d + 1),
        if j ≤ i then zchoose t i * (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (j : ℤ) ^ k else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (d + 1)).filter (fun j => j ≤ i) = Finset.range (i + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.sum_filter, Finset.sum_mul]
  have hfilt : (Finset.range (d + 1)).filter (fun i => j ≤ i) = Finset.Icc j d := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt]

/-- Divisibility of a degree-`≤ d` binomially weighted integer polynomial on all of `ℤ`
is equivalent to divisibility on `{0, 1, …, d}`. -/
private lemma int_binomPoly_dvd_all_iff_range (d : ℕ) (c : ℕ → ℤ) (N : ℤ) :
    (∀ x : ℤ, N ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) ↔
      ∀ i ∈ Finset.range (d + 1),
        N ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (i : ℤ) ^ k := by
  constructor
  · intro hall i _
    exact hall (i : ℤ)
  · intro hrange x
    have hrew : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k =
        ∑ j ∈ Finset.range (d + 1), newtonCoeff d x j *
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (j : ℤ) ^ k := by
      have h1 : ∀ k ∈ Finset.range (d + 1),
          (d.choose k : ℤ) * c k * x ^ k =
            ∑ j ∈ Finset.range (d + 1),
              newtonCoeff d x j * ((d.choose k : ℤ) * c k * (j : ℤ) ^ k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [int_pow_eq_sum_newton (Nat.lt_succ_iff.1 hk) x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hrew]
    exact Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (hrange j hj) _

/-- **Newton Shift Reduction**: over any commutative ring `R` surjected onto by `ℤ`
(in particular every `ZMod N`), existence of a degree-`d` shift-annihilator with target `γ`
over some finite shift set `A` is equivalent to existence of weights `w' : Fin (d + 1) → R`
on `{0, 1, …, d}`. -/
theorem exists_shiftAnnihilator_iff_support_range {R : Type*} [CommRing R]
    (hsurj : Function.Surjective (Int.cast : ℤ → R)) (d : ℕ) (γ : R) :
    (∃ (A : Finset R) (w : R → R), IsShiftAnnihilator d γ A w) ↔
      ∃ w' : Fin (d + 1) → R,
        (∀ k < d, (d.choose k : R) * ∑ i : Fin (d + 1), w' i * (i.1 : R) ^ k = 0) ∧
        ∑ i : Fin (d + 1), w' i * (i.1 : R) ^ d = γ := by
  classical
  constructor
  · rintro ⟨A, w, hlow, htop⟩
    let lift : R → ℤ := fun a => Classical.choose (hsurj a)
    have hlift : ∀ a : R, (lift a : R) = a := fun a => Classical.choose_spec (hsurj a)
    let w' : Fin (d + 1) → R := fun j =>
      ∑ a ∈ A, w a * (newtonCoeff d (lift a) j.1 : R)
    have hmom : ∀ k ≤ d, ∑ j : Fin (d + 1), w' j * (j.1 : R) ^ k = ∑ a ∈ A, w a * a ^ k := by
      intro k hk
      dsimp only [w']
      rw [Fin.sum_univ_eq_sum_range (fun j => (∑ a ∈ A, w a * (newtonCoeff d (lift a) j : R)) * (j : R) ^ k)]
      have h1 : ∀ j ∈ Finset.range (d + 1),
          (∑ a ∈ A, w a * (newtonCoeff d (lift a) j : R)) * (j : R) ^ k =
            ∑ a ∈ A, w a * ((newtonCoeff d (lift a) j : R) * (j : R) ^ k) := by
        intro j _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hid := congr_arg (Int.cast (R := R)) (int_pow_eq_sum_newton hk (lift a))
      push_cast at hid
      rw [hlift a] at hid
      exact hid.symm
    refine ⟨w', fun k hk => ?_, ?_⟩
    · rw [hmom k (le_of_lt hk)]
      exact hlow k hk
    · rw [hmom d le_rfl]
      exact htop
  · rintro ⟨w', hlow, htop⟩
    let f : Fin (d + 1) → R := fun i => (i.1 : R)
    let A : Finset R := Finset.univ.image f
    let w : R → R := fun b => ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => f i = b), w' i
    have hmom : ∀ k : ℕ, ∑ b ∈ A, w b * b ^ k = ∑ i : Fin (d + 1), w' i * (i.1 : R) ^ k := by
      intro k
      have h1 : ∀ b ∈ A, w b * b ^ k =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => f i = b), w' i * (i.1 : R) ^ k := by
        intro b _
        dsimp only [w]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        rw [← hi.2]
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi) _
    refine ⟨A, w, fun k hk => ?_, ?_⟩
    · rw [hmom k]
      exact hlow k hk
    · rw [hmom d]
      exact htop

/-- Specialization of Newton Shift Reduction to `ZMod n` for any `n ≥ 1`. -/
theorem exists_shiftAnnihilator_zmod_iff_support_range {n : ℕ} [NeZero n] (d : ℕ) (γ : ZMod n) :
    (∃ (A : Finset (ZMod n)) (w : ZMod n → ZMod n), IsShiftAnnihilator d γ A w) ↔
      ∃ w' : Fin (d + 1) → ZMod n,
        (∀ k < d, (d.choose k : ZMod n) * ∑ i : Fin (d + 1), w' i * (i.1 : ZMod n) ^ k = 0) ∧
        ∑ i : Fin (d + 1), w' i * (i.1 : ZMod n) ^ d = γ :=
  exists_shiftAnnihilator_iff_support_range (fun a => ⟨(a.val : ℤ), by simp⟩) d γ

/-! ### Finite-Ring Linear System Duality over `ZMod (p ^ m)` -/

/-- `p`-adic valuation on `ZMod (p ^ m)`: `m` for `0`, and `multiplicity p x.val < m` for `x ≠ 0`. -/
private noncomputable def zmodPowVal {p m : ℕ} (x : ZMod (p ^ m)) : ℕ :=
  if x = 0 then m else multiplicity p x.val

private lemma zmodPowVal_lt_of_ne_zero {p m : ℕ} [hp : Fact p.Prime] {x : ZMod (p ^ m)}
    (hx : x ≠ 0) : zmodPowVal x < m := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  unfold zmodPowVal
  simp only [hx, ↓reduceIte]
  have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).1 h0))
  have hxval_lt : x.val < p ^ m := ZMod.val_lt x
  by_contra hge
  push Not at hge
  have hdvd : p ^ m ∣ x.val :=
    dvd_trans (pow_dvd_pow p hge) ((multiplicity_dvd_iff _ _).2 (Or.inr le_rfl))
  have hle : p ^ m ≤ x.val := Nat.le_of_dvd hxval_pos hdvd
  omega

private lemma zmodPow_exists_unit_mul_pow {p m : ℕ} [hp : Fact p.Prime] {x : ZMod (p ^ m)}
    (hx : x ≠ 0) :
    ∃ u : (ZMod (p ^ m))ˣ, x = (u : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ zmodPowVal x := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  set v := zmodPowVal x
  have hv_eq : v = multiplicity p x.val := by simp [v, zmodPowVal, hx]
  have hxval_ne : x.val ≠ 0 := fun h0 => hx ((ZMod.val_eq_zero x).1 h0)
  have hdvd : p ^ v ∣ x.val := by
    rw [hv_eq]
    exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
  obtain ⟨a, ha⟩ := hdvd
  have hnd_a : ¬ p ∣ a := by
    intro hpa
    have hdvd1 : p ^ (v + 1) ∣ x.val := by
      rw [ha, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ v) hpa
    rcases (multiplicity_dvd_iff (v + 1) x.val).1 hdvd1 with h0 | hle
    · exact hxval_ne h0
    · rw [← hv_eq] at hle; omega
  have hcop : Nat.Coprime a (p ^ m) :=
    (hp.out.coprime_iff_not_dvd.2 hnd_a).symm.pow_right m
  let u : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime a hcop
  refine ⟨u, ?_⟩
  have hcast : ((x.val : ℕ) : ZMod (p ^ m)) = x := ZMod.natCast_zmod_val x
  rw [← hcast, ha]
  push_cast
  have hu : (u : ZMod (p ^ m)) = (a : ZMod (p ^ m)) := ZMod.coe_unitOfCoprime a hcop
  rw [hu, mul_comm]

private lemma zmodPow_dvd_of_val_le {p m : ℕ} [hp : Fact p.Prime] {x y : ZMod (p ^ m)}
    (h : zmodPowVal x ≤ zmodPowVal y) : x ∣ y := by
  by_cases hy : y = 0
  · rw [hy]; exact dvd_zero x
  · set vx := zmodPowVal x
    set vy := zmodPowVal y
    have hy_lt : vy < m := zmodPowVal_lt_of_ne_zero hy
    have hx : x ≠ 0 := by
      intro hx0
      have : vx = m := by simp [vx, zmodPowVal, hx0]
      omega
    obtain ⟨ux, hux⟩ := zmodPow_exists_unit_mul_pow hx
    obtain ⟨uy, huy⟩ := zmodPow_exists_unit_mul_pow hy
    refine ⟨((ux⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (uy : ZMod (p ^ m)) *
      (p : ZMod (p ^ m)) ^ (vy - vx), ?_⟩
    have hpow : (p : ZMod (p ^ m)) ^ vx * (p : ZMod (p ^ m)) ^ (vy - vx) =
        (p : ZMod (p ^ m)) ^ vy := by
      rw [← pow_add, Nat.add_sub_of_le h]
    calc y = (uy : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ vy := huy
      _ = ((ux : ZMod (p ^ m)) * ((ux⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) *
          (uy : ZMod (p ^ m)) *
          ((p : ZMod (p ^ m)) ^ vx * (p : ZMod (p ^ m)) ^ (vy - vx)) := by
          rw [Units.mul_inv, one_mul, hpow]
      _ = ((ux : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ vx) *
          (((ux⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (uy : ZMod (p ^ m)) *
            (p : ZMod (p ^ m)) ^ (vy - vx)) := by ring
      _ = x * (((ux⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (uy : ZMod (p ^ m)) *
            (p : ZMod (p ^ m)) ^ (vy - vx)) := by rw [← hux]

private lemma zmodPow_dvd_of_annihilator {p m : ℕ} [hp : Fact p.Prime] {d₀ b₀ : ZMod (p ^ m)}
    (hann : ∀ u : ZMod (p ^ m), u * d₀ = 0 → u * b₀ = 0) : d₀ ∣ b₀ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  by_cases hd₀ : d₀ = 0
  · have hb₀ : b₀ = 0 := by simpa [hd₀] using hann 1 (by simp [hd₀])
    rw [hd₀, hb₀]
  · obtain ⟨u, hu⟩ := zmodPow_exists_unit_mul_pow hd₀
    set k := zmodPowVal d₀
    have hk_lt : k < m := zmodPowVal_lt_of_ne_zero hd₀
    have hpk_ann : (p : ZMod (p ^ m)) ^ (m - k) * d₀ = 0 := by
      rw [hu]
      calc (p : ZMod (p ^ m)) ^ (m - k) * ((u : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ k)
          = (u : ZMod (p ^ m)) * ((p : ZMod (p ^ m)) ^ (m - k) * (p : ZMod (p ^ m)) ^ k) := by ring
        _ = (u : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ m := by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
        _ = 0 := by
          have h0 : (p : ZMod (p ^ m)) ^ m = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_self]
          rw [h0, mul_zero]
    have hpb0 : (p : ZMod (p ^ m)) ^ (m - k) * b₀ = 0 := hann _ hpk_ann
    apply zmodPow_dvd_of_val_le
    by_cases hb0 : b₀ = 0
    · simp only [zmodPowVal, hb0, ↓reduceIte]
      exact le_of_lt hk_lt
    · have hcast : ((p ^ (m - k) * b₀.val : ℕ) : ZMod (p ^ m)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact hpb0
      rw [ZMod.natCast_eq_zero_iff] at hcast
      have hpow : p ^ m = p ^ (m - k) * p ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
      have hcast' : p ^ (m - k) * p ^ k ∣ p ^ (m - k) * b₀.val := by
        rwa [← hpow]
      have hpk_dvd : p ^ k ∣ b₀.val :=
        (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.out.pos)).1 hcast'
      have hbval_ne : b₀.val ≠ 0 := fun h0 => hb0 ((ZMod.val_eq_zero b₀).1 h0)
      rcases (multiplicity_dvd_iff k b₀.val).1 hpk_dvd with h0 | hle
      · exact absurd h0 hbval_ne
      · change k ≤ if b₀ = 0 then m else multiplicity p b₀.val
        simp only [hb0, ↓reduceIte]
        exact hle

/-- **Finite-Ring Linear System Duality over `ZMod (p ^ m)`** (minimum-`v_p` pivoting induction):
for any matrix `M` over `ZMod (p ^ m)` and vector `b`, `M * w = b` is solvable iff
every left kernel vector `u` of `M` is orthogonal to `b`. -/
theorem zmod_pow_linear_system_solvable_iff {p m r c : ℕ} [hp : Fact p.Prime]
    (M : Matrix (Fin r) (Fin c) (ZMod (p ^ m))) (b : Fin r → ZMod (p ^ m)) :
    (∃ w : Fin c → ZMod (p ^ m), M.mulVec w = b) ↔
      ∀ u : Fin r → ZMod (p ^ m), M.vecMul u = 0 → dotProduct u b = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ u hu
    rw [Matrix.dotProduct_mulVec, hu, zero_dotProduct]
  · induction r generalizing c with
    | zero =>
      intro _
      exact ⟨0, Subsingleton.elim _ _⟩
    | succ r ih =>
      intro hdual
      -- Case 1: `M = 0`
      by_cases hM0 : M = 0
      · refine ⟨0, ?_⟩
        funext i
        rw [hM0, Matrix.zero_mulVec]
        have hu0 : (0 : Matrix (Fin (r + 1)) (Fin c) (ZMod (p ^ m))).vecMul (Pi.single i 1) = 0 := by
          simp
        have hbi := hdual (Pi.single i 1) (hM0 ▸ hu0)
        simp only [dotProduct] at hbi
        rw [Finset.sum_eq_single i] at hbi
        · simp only [Pi.single_eq_same, one_mul] at hbi
          exact hbi.symm
        · intro k _ hki
          simp [Pi.single_eq_of_ne hki]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · -- Case 2: `M ≠ 0`, so `c = c' + 1` and there is a minimum-`v_p` pivot `(i₀, j₀)`
        have hc_pos : 0 < c := by
          by_contra hc0
          push Not at hc0
          have hc0' : c = 0 := Nat.eq_zero_of_le_zero hc0
          subst hc0'
          apply hM0
          ext i j
          exact Fin.elim0 j
        obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc_pos)
        let idxSet : Finset (Fin (r + 1) × Fin (c' + 1)) := Finset.univ
        have hne : idxSet.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
        obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ :=
          Finset.exists_min_image idxSet (fun ij => zmodPowVal (M ij.1 ij.2)) hne
        -- Swap row `i₀` to `0` and col `j₀` to `0`
        let eR : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 i₀
        let eC : Equiv.Perm (Fin (c' + 1)) := Equiv.swap 0 j₀
        let M1 : Matrix (Fin (r + 1)) (Fin (c' + 1)) (ZMod (p ^ m)) := M.submatrix eR eC
        let b1 : Fin (r + 1) → ZMod (p ^ m) := b ∘ eR
        have hdual1 : ∀ u : Fin (r + 1) → ZMod (p ^ m), M1.vecMul u = 0 → dotProduct u b1 = 0 := by
          intro u hu
          let u' : Fin (r + 1) → ZMod (p ^ m) := u ∘ eR.symm
          have hu' : M.vecMul u' = 0 := by
            funext j
            have hj := congr_fun hu (eC.symm j)
            simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj ⊢
            rw [← hj]
            exact Fintype.sum_equiv eR.symm _ _ fun i => by
              simp [u', M1]
          have hdot := hdual u' hu'
          simp only [dotProduct] at hdot ⊢
          rw [← hdot]
          exact Fintype.sum_equiv eR _ _ fun i => by
            simp [u', b1]
        -- Pivot `d₀ = M1 0 0 = M i₀ j₀` divides every entry of `M1`
        set d₀ : ZMod (p ^ m) := M1 0 0
        have hd₀_dvd : ∀ i j, d₀ ∣ M1 i j := by
          intro i j
          apply zmodPow_dvd_of_val_le
          have h1 : M1 0 0 = M i₀ j₀ := by simp [M1, eR, eC]
          change zmodPowVal (M1 0 0) ≤ zmodPowVal (M (eR i) (eC j))
          rw [h1]
          exact hmin (eR i, eC j) (Finset.mem_univ _)
        let q : Fin r → ZMod (p ^ m) := fun i => Classical.choose (hd₀_dvd i.succ 0)
        have hq : ∀ i : Fin r, M1 i.succ 0 = d₀ * q i :=
          fun i => Classical.choose_spec (hd₀_dvd i.succ 0)
        let s : Fin c' → ZMod (p ^ m) := fun j => Classical.choose (hd₀_dvd 0 j.succ)
        have hs : ∀ j : Fin c', M1 0 j.succ = d₀ * s j :=
          fun j => Classical.choose_spec (hd₀_dvd 0 j.succ)
        -- Eliminate first column and first row to form the `r × c'` Schur complement `Msub` and `bsub`
        let Msub : Matrix (Fin r) (Fin c') (ZMod (p ^ m)) :=
          fun i j => M1 i.succ j.succ - q i * M1 0 j.succ
        let bsub : Fin r → ZMod (p ^ m) := fun i => b1 i.succ - q i * b1 0
        -- Step A: solve the `(0, 0)` scalar equation `d₀ * w₀' = b1 0`
        have hd₀_dvd_b0 : d₀ ∣ b1 0 := by
          apply zmodPow_dvd_of_annihilator
          intro u₀ hu₀
          let u : Fin (r + 1) → ZMod (p ^ m) := Fin.cons u₀ 0
          have hu : M1.vecMul u = 0 := by
            funext j
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero,
              Fin.cons_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
            refine Fin.cases ?_ ?_ j
            · exact hu₀
            · intro j'
              rw [hs j', ← mul_assoc, hu₀, zero_mul]
          have hdot := hdual1 u hu
          simpa [dotProduct, Fin.sum_univ_succ, u] using hdot
        obtain ⟨w₀', hw₀'⟩ := hd₀_dvd_b0
        -- Step B: verify duality hypothesis for `(Msub, bsub)`
        have hdual_sub : ∀ us : Fin r → ZMod (p ^ m), Msub.vecMul us = 0 → dotProduct us bsub = 0 := by
          intro us hus
          let u : Fin (r + 1) → ZMod (p ^ m) := Fin.cons (-∑ i : Fin r, us i * q i) us
          have hu : M1.vecMul u = 0 := by
            funext j
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero,
              Fin.cons_succ, Pi.zero_apply]
            refine Fin.cases ?_ ?_ j
            · change (-(∑ i : Fin r, us i * q i)) * d₀ + ∑ i : Fin r, us i * M1 i.succ 0 = 0
              have hsum : ∑ i : Fin r, us i * M1 i.succ 0 = (∑ i : Fin r, us i * q i) * d₀ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by rw [hq i]; ring
              rw [hsum]; ring
            · intro j'
              have hj := congr_fun hus j'
              simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Msub] at hj
              have hrew : (-(∑ i : Fin r, us i * q i)) * M1 0 j'.succ +
                    ∑ i : Fin r, us i * M1 i.succ j'.succ =
                  ∑ i : Fin r, us i * (M1 i.succ j'.succ - q i * M1 0 j'.succ) := by
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hrew, hj]
          have hdot := hdual1 u hu
          simp only [dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ] at hdot
          have hrew : dotProduct us bsub =
              (-(∑ i : Fin r, us i * q i)) * b1 0 + ∑ i : Fin r, us i * b1 i.succ := by
            simp only [dotProduct, bsub, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hrew, hdot]
        -- Step C: apply IH to `(Msub, bsub)` and lift back to `(M1, b1)` and `(M, b)`
        obtain ⟨wsub, hwsub⟩ := ih Msub bsub hdual_sub
        let w1 : Fin (c' + 1) → ZMod (p ^ m) :=
          Fin.cons (w₀' - ∑ j : Fin c', s j * wsub j) wsub
        have hw1 : M1.mulVec w1 = b1 := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, w1, Fin.cons_zero, Fin.cons_succ]
            change d₀ * (w₀' - ∑ j : Fin c', s j * wsub j) + ∑ j : Fin c', M1 0 j.succ * wsub j = b1 0
            have hsum : ∑ j : Fin c', M1 0 j.succ * wsub j = d₀ * ∑ j : Fin c', s j * wsub j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [hs j]; ring
            rw [hsum, mul_sub, sub_add_cancel, hw₀']
          · intro i'
            have hi' := congr_fun hwsub i'
            simp only [Matrix.mulVec, dotProduct, Msub, bsub] at hi'
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, w1, Fin.cons_zero, Fin.cons_succ]
            have hrew : M1 i'.succ 0 * (w₀' - ∑ j : Fin c', s j * wsub j) +
                  ∑ j : Fin c', M1 i'.succ j.succ * wsub j =
                q i' * b1 0 + ∑ j : Fin c', (M1 i'.succ j.succ - q i' * M1 0 j.succ) * wsub j := by
              rw [hq i', hw₀']
              have hsum1 : d₀ * q i' * (∑ j : Fin c', s j * wsub j) =
                  ∑ j : Fin c', q i' * M1 0 j.succ * wsub j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [hs j]; ring
              rw [mul_sub, hsum1]
              have hsum2 : (∑ j : Fin c', M1 i'.succ j.succ * wsub j) -
                    ∑ j : Fin c', q i' * M1 0 j.succ * wsub j =
                  ∑ j : Fin c', (M1 i'.succ j.succ - q i' * M1 0 j.succ) * wsub j := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              linear_combination hsum2
            rw [hrew, hi']
            ring
        refine ⟨w1 ∘ eC.symm, ?_⟩
        funext i
        have hi := congr_fun hw1 (eR.symm i)
        simp only [Matrix.mulVec, dotProduct] at hi ⊢
        have hbi : b1 (eR.symm i) = b i := by simp [b1]
        rw [← hbi, ← hi]
        exact Fintype.sum_equiv eC.symm _ _ fun j => by
          simp [M1]

/-- **Exact Pontryagin Duality (`ALL primes p, ALL d, m, v` with `v < m`)**:
A degree-`d` shift-annihilator with target `p ^ v` over `ZMod (p ^ m)` exists if and only if
no bounded `(m - 1 - v)`-level fixed-divisor polynomial vanishes modulo `p ^ m` on `ℤ`. -/
theorem exists_shiftAnnihilator_pow_zmod_pow_iff {p d m v : ℕ} [hp : Fact p.Prime]
    (hv : v < m) :
    (∃ (A : Finset (ZMod (p ^ m))) (w : ZMod (p ^ m) → ZMod (p ^ m)),
      IsShiftAnnihilator d ((p : ZMod (p ^ m)) ^ v) A w) ↔
      ¬ HasLeSLevelFixedDivisor p d (m - 1 - v) m := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hsurj : Function.Surjective (Int.cast : ℤ → ZMod (p ^ m)) := fun a =>
    ⟨(a.val : ℤ), by simp⟩
  rw [exists_shiftAnnihilator_iff_support_range hsurj]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod (p ^ m)) :=
    fun k i => ((d.choose k.1 : ℕ) : ZMod (p ^ m)) * (i.1 : ZMod (p ^ m)) ^ k.1
  let b : Fin (d + 1) → ZMod (p ^ m) :=
    fun k => if k.1 = d then (p : ZMod (p ^ m)) ^ v else 0
  have hsys : (∃ w' : Fin (d + 1) → ZMod (p ^ m),
        (∀ k < d, (d.choose k : ZMod (p ^ m)) * ∑ i : Fin (d + 1), w' i * (i.1 : ZMod (p ^ m)) ^ k = 0) ∧
        ∑ i : Fin (d + 1), w' i * (i.1 : ZMod (p ^ m)) ^ d = (p : ZMod (p ^ m)) ^ v) ↔
      ∃ w' : Fin (d + 1) → ZMod (p ^ m), M.mulVec w' = b := by
    refine exists_congr fun w' => ⟨?_, ?_⟩
    · rintro ⟨hlow, htop⟩
      funext k
      simp only [Matrix.mulVec, dotProduct, M, b]
      by_cases hkd : k.1 = d
      · simp only [hkd, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
        rw [← htop]
        refine Finset.sum_congr rfl fun i _ => by ring
      · have hlt : k.1 < d := by omega
        simp only [hkd, ↓reduceIte]
        rw [← hlow k.1 hlt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    · intro hmul
      refine ⟨fun k hk => ?_, ?_⟩
      · have hk' := congr_fun hmul ⟨k, by omega⟩
        simp only [Matrix.mulVec, dotProduct, M, b, ne_of_lt hk, ↓reduceIte] at hk'
        rw [Finset.mul_sum, ← hk']
        refine Finset.sum_congr rfl fun i _ => by ring
      · have hd' := congr_fun hmul ⟨d, Nat.lt_succ_self d⟩
        simp only [Matrix.mulVec, dotProduct, M, b, ↓reduceIte, Nat.choose_self, Nat.cast_one,
          one_mul] at hd'
        rw [← hd']
        refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsys, zmod_pow_linear_system_solvable_iff]
  have hnot_iff : (∀ u : Fin (d + 1) → ZMod (p ^ m), M.vecMul u = 0 → dotProduct u b = 0) ↔
      ¬ ∃ u : Fin (d + 1) → ZMod (p ^ m), M.vecMul u = 0 ∧ dotProduct u b ≠ 0 := by
    push Not; rfl
  rw [hnot_iff, not_iff_not]
  have hmv : m - 1 - v + 1 = m - v := by omega
  have hpv_ne : (p : ℤ) ^ v ≠ 0 := pow_ne_zero v (by exact_mod_cast hp.out.ne_zero)
  have hpow_split : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ (m - 1 - v + 1) * (p : ℤ) ^ v := by
    push_cast
    rw [← pow_add, hmv, Nat.sub_add_cancel hv.le]
  constructor
  · rintro ⟨u, huM, hub⟩
    let c : ℕ → ℤ := fun k => if hk : k < d + 1 then (u ⟨k, hk⟩).val else 0
    refine ⟨c, ?_, ?_⟩
    · intro hdvd
      apply hub
      have hdot : dotProduct u b = u ⟨d, Nat.lt_succ_self d⟩ * (p : ZMod (p ^ m)) ^ v := by
        simp only [dotProduct, b, mul_ite, mul_zero]
        rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
        · simp
        · intro k _ hkne
          have hkval : k.1 ≠ d := fun h => hkne (Fin.ext h)
          simp [hkval]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hdot]
      have hcd : c d = ((u ⟨d, Nat.lt_succ_self d⟩).val : ℤ) := by simp [c]
      rw [hcd] at hdvd
      have hdvd_m : ((p ^ m : ℕ) : ℤ) ∣ ((u ⟨d, Nat.lt_succ_self d⟩).val : ℤ) * (p : ℤ) ^ v := by
        rw [hpow_split]
        exact mul_dvd_mul_right hdvd ((p : ℤ) ^ v)
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).2 hdvd_m
      push_cast at h0
      simpa only [ZMod.natCast_zmod_val] using h0
    · rw [int_binomPoly_dvd_all_iff_range]
      intro i hi
      rw [Finset.mem_range] at hi
      have hui := congr_fun huM ⟨i, hi⟩
      simp only [Matrix.vecMul, dotProduct, M, Pi.zero_apply] at hui
      have hcast : ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (i : ℤ) ^ k : ℤ) :
          ZMod (p ^ m)) = 0 := by
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun k => (d.choose k : ZMod (p ^ m)) * (c k : ZMod (p ^ m)) * (i : ZMod (p ^ m)) ^ k)]
        rw [← hui]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hck : (c k.1 : ZMod (p ^ m)) = u k := by
          simp only [c, k.2, ↓reduceDIte, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hck]
        ring
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).1 hcast
      simpa only [Nat.cast_pow] using hdvd
  · rintro ⟨c, hnd, hdiv⟩
    let u : Fin (d + 1) → ZMod (p ^ m) := fun k => (c k.1 : ZMod (p ^ m))
    refine ⟨u, ?_, ?_⟩
    · funext i
      simp only [Matrix.vecMul, dotProduct, M, u, Pi.zero_apply]
      have h0 : ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (i.1 : ℤ) ^ k : ℤ) :
          ZMod (p ^ m)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa only [Nat.cast_pow] using hdiv (i.1 : ℤ)
      push_cast at h0
      rw [← h0, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by ring
    · have hdot : dotProduct u b = (c d : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ v := by
        simp only [dotProduct, b, u, mul_ite, mul_zero]
        rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
        · simp
        · intro k _ hkne
          have hkval : k.1 ≠ d := fun h => hkne (Fin.ext h)
          simp [hkval]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hdot]
      intro h0
      have hcast : (((c d * (p : ℤ) ^ v : ℤ) : ZMod (p ^ m))) = 0 := by
        push_cast; exact h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hpow_split] at hcast
      exact hnd ((mul_dvd_mul_iff_right hpv_ne).1 hcast)

/-- Exact Pontryagin duality formulated directly with `HasSLevelFixedDivisor`. -/
theorem exists_shiftAnnihilator_pow_zmod_pow_iff_not_sLevel {p d m v : ℕ} [hp : Fact p.Prime]
    (hv : v < m) :
    (∃ (A : Finset (ZMod (p ^ m))) (w : ZMod (p ^ m) → ZMod (p ^ m)),
      IsShiftAnnihilator d ((p : ZMod (p ^ m)) ^ v) A w) ↔
      ¬ HasSLevelFixedDivisor p d (m - 1 - v) m := by
  rw [exists_shiftAnnihilator_pow_zmod_pow_iff hv,
    hasSLevelFixedDivisor_iff_hasLeSLevelFixedDivisor]

/-- Achievable shift-annihilator targets over any commutative ring form an ideal; over
`ZMod (p ^ m)`, any nonzero achievable target `γ` generates the entire ideal
`(p ^ padicValNat p γ.val) ⊆ ZMod (p ^ m)`. -/
def shiftAnnihilatorTargetIdeal {R : Type*} [CommRing R] (d : ℕ) : Ideal R where
  carrier := {γ : R | ∃ (A : Finset R) (w : R → R), IsShiftAnnihilator d γ A w}
  zero_mem' := ⟨∅, fun _ => 0, fun _ _ => by simp, by simp⟩
  add_mem' := by
    classical
    rintro γ₁ γ₂ ⟨A₁, w₁, h₁⟩ ⟨A₂, w₂, h₂⟩
    refine ⟨A₁ ∪ A₂, fun a => (if a ∈ A₁ then w₁ a else 0) + (if a ∈ A₂ then w₂ a else 0), ?_, ?_⟩
    · intro k hk
      have hsum : ∑ a ∈ A₁ ∪ A₂,
            ((if a ∈ A₁ then w₁ a else 0) + (if a ∈ A₂ then w₂ a else 0)) * a ^ k =
          (∑ a ∈ A₁, w₁ a * a ^ k) + (∑ a ∈ A₂, w₂ a * a ^ k) := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun a ha => by simp [ha]
          · intro a _ ha; simp [ha]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun a ha => by simp [ha]
          · intro a _ ha; simp [ha]
      rw [hsum, mul_add, h₁.1 k hk, h₂.1 k hk, add_zero]
    · have hsum : ∑ a ∈ A₁ ∪ A₂,
            ((if a ∈ A₁ then w₁ a else 0) + (if a ∈ A₂ then w₂ a else 0)) * a ^ d =
          (∑ a ∈ A₁, w₁ a * a ^ d) + (∑ a ∈ A₂, w₂ a * a ^ d) := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun a ha => by simp [ha]
          · intro a _ ha; simp [ha]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun a ha => by simp [ha]
          · intro a _ ha; simp [ha]
      rw [hsum, h₁.2, h₂.2]
  smul_mem' := by
    rintro μ γ ⟨A, w, h⟩
    exact ⟨A, fun a => μ * w a, h.scale_weights μ⟩

/-- **Target Ideal Closure over `ZMod (p ^ m)`**: if `IsShiftAnnihilator d γ A w` holds with
`γ ≠ 0`, then `padicValNat p γ.val < m` and every power `(p : ZMod (p ^ m)) ^ v'` with
`padicValNat p γ.val ≤ v'` is achievable on the same shift set `A`. -/
theorem shiftAnnihilator_target_ideal_closure {p d m : ℕ} [hp : Fact p.Prime]
    {γ : ZMod (p ^ m)} {A : Finset (ZMod (p ^ m))} {w : ZMod (p ^ m) → ZMod (p ^ m)}
    (h : IsShiftAnnihilator d γ A w) (hγ : γ ≠ 0) :
    padicValNat p γ.val < m ∧
      ∀ v' : ℕ, padicValNat p γ.val ≤ v' →
        ∃ w' : ZMod (p ^ m) → ZMod (p ^ m),
          IsShiftAnnihilator d ((p : ZMod (p ^ m)) ^ v') A w' := by
  set v := padicValNat p γ.val
  have hv_eq : zmodPowVal γ = v := by
    simp only [zmodPowVal, hγ, ↓reduceIte, Nat.padicValNat_def, v]
  have hv_lt : v < m := by
    rw [← hv_eq]
    exact zmodPowVal_lt_of_ne_zero hγ
  refine ⟨hv_lt, fun v' hv' => ?_⟩
  obtain ⟨u, hu⟩ := zmodPow_exists_unit_mul_pow hγ
  rw [hv_eq] at hu
  let μ : ZMod (p ^ m) := ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
    (p : ZMod (p ^ m)) ^ (v' - v)
  refine ⟨fun a => μ * w a, ?_⟩
  have hscaled := h.scale_weights μ
  have hμγ : μ * γ = (p : ZMod (p ^ m)) ^ v' := by
    dsimp only [μ]
    calc ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (v' - v) * γ
        = ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (v' - v) *
            ((u : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ v) := by rw [hu]
      _ = (((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (u : ZMod (p ^ m))) *
          ((p : ZMod (p ^ m)) ^ (v' - v) * (p : ZMod (p ^ m)) ^ v) := by ring
      _ = (p : ZMod (p ^ m)) ^ v' := by
          rw [Units.inv_mul, one_mul, ← pow_add, Nat.sub_add_cancel hv']
  rwa [hμγ] at hscaled

/-! ## Section 2 (Part 2): Leading-Digit Clamping `clampStep`, Iterated Excess `sLevelExcessRadix`, & Saturation -/

/-- Leading-digit clamping operator `T_p(d)`:
- if `d < p`, `d` is fixed;
- if `p ≤ d < p ^ 2`, `d ↦ d % p`;
- if `d ≥ p ^ 2` with `d = a * p ^ L + b * p ^ (L - 1) + t` (`L = ⌊log_p d⌋ ≥ 2`, `1 ≤ a < p`,
  `b < p`, `t < p ^ (L - 1)`), `d ↦ min a b * p ^ (L - 1) + t`. -/
def clampStep (p d : ℕ) : ℕ :=
  if d < p then d
  else if d < p ^ 2 then d % p
  else
    let L := Nat.log p d
    let a := d / p ^ L
    let rem := d % p ^ L
    let b := rem / p ^ (L - 1)
    let t := rem % p ^ (L - 1)
    min a b * p ^ (L - 1) + t

/-- Iterated `s`-level excess radix sum `r_p(d, s) = (d - T_p^{[s]}(d)) / p + r_p(T_p^{[s]}(d))`. -/
def sLevelExcessRadix (p d s : ℕ) : ℕ :=
  let d' := (clampStep p)^[s] d
  (d - d') / p + excessRadixSum p d'

/-- Base-`p` decomposition helper for `d ≥ p ^ 2`. -/
private lemma clampStep_decomp {p d : ℕ} (hp : 2 ≤ p) (hd : p ^ 2 ≤ d) :
    let L := Nat.log p d
    let a := d / p ^ L
    let rem := d % p ^ L
    let b := rem / p ^ (L - 1)
    let t := rem % p ^ (L - 1)
    2 ≤ L ∧ 1 ≤ a ∧ a < p ∧ b < p ∧ t < p ^ (L - 1) ∧
      d = a * p ^ L + b * p ^ (L - 1) + t ∧
      clampStep p d = min a b * p ^ (L - 1) + t := by
  have hd_not_lt1 : ¬ d < p := by
    have : p ≤ p ^ 2 := by nlinarith
    omega
  have hd_not_lt2 : ¬ d < p ^ 2 := by omega
  dsimp only
  set L := Nat.log p d
  set a := d / p ^ L
  set rem := d % p ^ L
  set b := rem / p ^ (L - 1)
  set t := rem % p ^ (L - 1)
  have hL2 : 2 ≤ L := Nat.le_log_of_pow_le (by omega) hd
  have hpowL_pos : 0 < p ^ L := Nat.pow_pos (by omega)
  have hpowL1_pos : 0 < p ^ (L - 1) := Nat.pow_pos (by omega)
  have hpow_eq : p ^ L = p * p ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
  have hd_pos : 0 < d := lt_of_lt_of_le (by nlinarith) hd
  have hpow_le : p ^ L ≤ d := Nat.pow_log_le_self p (Nat.ne_of_gt hd_pos)
  have hd_lt : d < p ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) d
  have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le hpowL_pos).2 (by simpa using hpow_le)
  have hap : a < p := by
    rw [Nat.div_lt_iff_lt_mul hpowL_pos]
    rw [pow_succ'] at hd_lt
    linarith
  have hrem_lt : rem < p ^ L := Nat.mod_lt d hpowL_pos
  have hbp : b < p := by
    rw [Nat.div_lt_iff_lt_mul hpowL1_pos]
    linarith [hrem_lt, hpow_eq]
  have ht_lt : t < p ^ (L - 1) := Nat.mod_lt rem hpowL1_pos
  have hd_eq : d = a * p ^ L + b * p ^ (L - 1) + t := by
    have h1 : p ^ L * a + rem = d := Nat.div_add_mod d (p ^ L)
    have h2 : p ^ (L - 1) * b + t = rem := Nat.div_add_mod rem (p ^ (L - 1))
    linarith
  have hcl : clampStep p d = min a b * p ^ (L - 1) + t := by
    unfold clampStep
    simp only [hd_not_lt1, hd_not_lt2, ↓reduceIte]
    rfl
  exact ⟨hL2, ha1, hap, hbp, ht_lt, hd_eq, hcl⟩

theorem clampStep_le {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : clampStep p d ≤ d := by
  by_cases h1 : d < p
  · simp [clampStep, h1]
  · by_cases h2 : d < p ^ 2
    · simp only [clampStep, h1, h2, ↓reduceIte]
      exact Nat.mod_le d p
    · push Not at h2
      obtain ⟨_, _, _, _, _, hd_eq, hcl⟩ := clampStep_decomp hp h2
      set L := Nat.log p d
      set a := d / p ^ L
      set b := d % p ^ L / p ^ (L - 1)
      set t := d % p ^ L % p ^ (L - 1)
      have hmin : min a b ≤ b := min_le_right a b
      have hmul : min a b * p ^ (L - 1) ≤ b * p ^ (L - 1) := Nat.mul_le_mul_right _ hmin
      omega

private lemma clampStep_iter_le {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    (clampStep p)^[s] d ≤ d := by
  induction s generalizing d with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (ih (clampStep p d)) (clampStep_le hp d)

theorem dvd_sub_clampStep {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : p ∣ d - clampStep p d := by
  by_cases h1 : d < p
  · simp [clampStep, h1]
  · by_cases h2 : d < p ^ 2
    · simp only [clampStep, h1, h2, ↓reduceIte]
      have hdm : p * (d / p) + d % p = d := Nat.div_add_mod d p
      refine ⟨d / p, ?_⟩
      omega
    · push Not at h2
      obtain ⟨hL2, _, _, _, _, hd_eq, hcl⟩ := clampStep_decomp hp h2
      set L := Nat.log p d
      set a := d / p ^ L
      set b := d % p ^ L / p ^ (L - 1)
      have hsub : d - clampStep p d = a * p ^ L + (b - min a b) * p ^ (L - 1) := by
        have hmin : min a b ≤ b := min_le_right a b
        have hmul : min a b * p ^ (L - 1) + (b - min a b) * p ^ (L - 1) = b * p ^ (L - 1) := by
          rw [← add_mul, Nat.add_sub_of_le hmin]
        omega
      rw [hsub]
      have hpL : p ∣ p ^ L := dvd_pow_self p (by omega)
      have hpL1 : p ∣ p ^ (L - 1) := dvd_pow_self p (by omega)
      exact dvd_add (dvd_mul_of_dvd_right hpL a) (dvd_mul_of_dvd_right hpL1 _)

private lemma dvd_sub_clampStep_iter {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    p ∣ d - (clampStep p)^[s] d := by
  induction s generalizing d with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (clampStep p)^[s] (clampStep p d) ≤ clampStep p d := clampStep_iter_le hp _ s
    have h2 : clampStep p d ≤ d := clampStep_le hp d
    have hsplit : d - (clampStep p)^[s] (clampStep p d) =
        (d - clampStep p d) + (clampStep p d - (clampStep p)^[s] (clampStep p d)) := by omega
    rw [hsplit]
    exact dvd_add (dvd_sub_clampStep hp d) (ih (clampStep p d))

/-- Carry-free base-`p` addition: `(d - clampStep p d) + clampStep p d = d` has zero carries. -/
theorem clampStep_carryFree {p : ℕ} (hp : 2 ≤ p) (d i : ℕ) :
    (d - clampStep p d) / p ^ i % p + clampStep p d / p ^ i % p = d / p ^ i % p := by
  by_cases h1 : d < p
  · simp [clampStep, h1]
  · by_cases h2 : d < p ^ 2
    · simp only [clampStep, h1, h2, ↓reduceIte]
      have hdm : p * (d / p) + d % p = d := Nat.div_add_mod d p
      have hsub : d - d % p = p * (d / p) := by omega
      rw [hsub]
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one, Nat.mul_mod_right, zero_add]
        rw [Nat.mod_mod]
      | succ i =>
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by omega : 0 < p),
          Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt d (by omega))
            (Nat.le_mul_of_pos_right p (Nat.pow_pos (by omega)))),
          Nat.zero_mod, add_zero, ← Nat.div_div_eq_div_mul]
    · push Not at h2
      obtain ⟨hL2, _, hap, hbp, ht_lt, hd_eq, hcl⟩ := clampStep_decomp hp h2
      set L := Nat.log p d
      set a := d / p ^ L
      set b := d % p ^ L / p ^ (L - 1)
      set t := d % p ^ L % p ^ (L - 1)
      have hmin_le : min a b ≤ b := min_le_right a b
      have hsub : d - clampStep p d = a * p ^ L + (b - min a b) * p ^ (L - 1) := by
        have hmul : min a b * p ^ (L - 1) + (b - min a b) * p ^ (L - 1) = b * p ^ (L - 1) := by
          rw [← add_mul, Nat.add_sub_of_le hmin_le]
        omega
      -- Helper to read base-`p` digit `i` of `x * p ^ L + y * p ^ (L - 1) + z` (`x, y < p`, `z < p ^ (L - 1)`)
      have hdigit : ∀ (x y z : ℕ), x < p → y < p → z < p ^ (L - 1) →
          (x * p ^ L + y * p ^ (L - 1) + z) / p ^ i % p =
            if i < L - 1 then z / p ^ i % p
            else if i = L - 1 then y
            else if i = L then x
            else 0 := by
        intro x y z hx hy hz
        have hpowL : p ^ L = p * p ^ (L - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
        have hrew : x * p ^ L + y * p ^ (L - 1) + z = (x * p + y) * p ^ (L - 1) + z := by
          rw [hpowL]; ring
        by_cases hi1 : i < L - 1
        · simp only [hi1, ↓reduceIte]
          have hpow_split : p ^ (L - 1) = p ^ i * p ^ (L - 1 - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi1.le]
          have hpow_pos : 0 < p ^ i := Nat.pow_pos (by omega)
          have hdiv : ((x * p + y) * p ^ (L - 1) + z) / p ^ i =
              (x * p + y) * p ^ (L - 1 - i) + z / p ^ i := by
            rw [hpow_split, show (x * p + y) * (p ^ i * p ^ (L - 1 - i)) =
                p ^ i * ((x * p + y) * p ^ (L - 1 - i)) by ring,
              Nat.mul_add_div hpow_pos]
          rw [hrew, hdiv]
          have hp_dvd : p ∣ (x * p + y) * p ^ (L - 1 - i) :=
            dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
          obtain ⟨q, hq⟩ := hp_dvd
          rw [hq, Nat.mul_add_mod]
        · simp only [hi1, ↓reduceIte]
          by_cases hi2 : i = L - 1
          · subst hi2
            simp only [↓reduceIte]
            rw [hrew, mul_comm (x * p + y), Nat.mul_add_div (Nat.pow_pos (by omega)),
              Nat.div_eq_of_lt hz, add_zero, mul_comm x p, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
          · simp only [hi2, ↓reduceIte]
            by_cases hi3 : i = L
            · subst hi3
              simp only [↓reduceIte]
              have hrem_lt : y * p ^ (L - 1) + z < p ^ L := by
                have h1 : y * p ^ (L - 1) ≤ (p - 1) * p ^ (L - 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                have h2 : (p - 1) * p ^ (L - 1) + p ^ (L - 1) = p * p ^ (L - 1) := by
                  have : (p - 1 + 1) * p ^ (L - 1) = p * p ^ (L - 1) := by
                    rw [Nat.sub_add_cancel (by omega)]
                  linarith
                omega
              rw [add_assoc, mul_comm x, Nat.mul_add_div (Nat.pow_pos (by omega)),
                Nat.div_eq_of_lt hrem_lt, add_zero, Nat.mod_eq_of_lt hx]
            · simp only [hi3, ↓reduceIte]
              have hilt : x * p ^ L + y * p ^ (L - 1) + z < p ^ i := by
                have hltL1 : x * p ^ L + y * p ^ (L - 1) + z < p ^ (L + 1) := by
                  have h1 : y * p ^ (L - 1) + z < p ^ L := by
                    have hy1 : y * p ^ (L - 1) ≤ (p - 1) * p ^ (L - 1) :=
                      Nat.mul_le_mul_right _ (by omega)
                    have hy2 : (p - 1) * p ^ (L - 1) + p ^ (L - 1) = p * p ^ (L - 1) := by
                      have : (p - 1 + 1) * p ^ (L - 1) = p * p ^ (L - 1) := by
                        rw [Nat.sub_add_cancel (by omega)]
                      linarith
                    omega
                  have hx1 : x * p ^ L ≤ (p - 1) * p ^ L := Nat.mul_le_mul_right _ (by omega)
                  have hx2 : (p - 1) * p ^ L + p ^ L = p ^ (L + 1) := by
                    rw [pow_succ']
                    have : (p - 1 + 1) * p ^ L = p * p ^ L := by rw [Nat.sub_add_cancel (by omega)]
                    linarith
                  omega
                exact lt_of_lt_of_le hltL1 (Nat.pow_le_pow_right (by omega) (by omega))
              rw [Nat.div_eq_of_lt hilt, Nat.zero_mod]
      have h1 := hdigit a (b - min a b) 0 hap (by omega) (Nat.pow_pos (by omega))
      have h2 := hdigit 0 (min a b) t (by omega) (lt_of_le_of_lt hmin_le hbp) ht_lt
      have h3 := hdigit a b t hap hbp ht_lt
      rw [hsub, hcl]
      conv_rhs => rw [hd_eq]
      simp only [add_zero] at h1
      simp only [zero_mul, zero_add] at h2
      rw [h1, h2, h3]
      split_ifs <;> simp [Nat.sub_add_cancel hmin_le]

theorem not_dvd_choose_clampStep {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    ¬ p ∣ d.choose (clampStep p d) := by
  rw [not_dvd_choose_iff_digits_le]
  intro i
  have h := clampStep_carryFree hp.out.two_le d i
  omega

theorem sLevelExcessRadix_zero (p d : ℕ) :
    sLevelExcessRadix p d 0 = excessRadixSum p d := by
  simp [sLevelExcessRadix]

theorem sLevelExcessRadix_succ {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    sLevelExcessRadix p d (s + 1) =
      (d - clampStep p d) / p + sLevelExcessRadix p (clampStep p d) s := by
  unfold sLevelExcessRadix
  rw [Function.iterate_succ_apply]
  dsimp only
  set d₁ := clampStep p d
  set d₂ := (clampStep p)^[s] d₁
  have hle1 : d₁ ≤ d := clampStep_le hp d
  have hle2 : d₂ ≤ d₁ := clampStep_iter_le hp d₁ s
  have hdvd1 : p ∣ d - d₁ := dvd_sub_clampStep hp d
  have hdvd2 : p ∣ d₁ - d₂ := dvd_sub_clampStep_iter hp d₁ s
  obtain ⟨q₁, hq₁⟩ := hdvd1
  obtain ⟨q₂, hq₂⟩ := hdvd2
  have hsub : d - d₂ = p * (q₁ + q₂) := by
    calc d - d₂ = (d - d₁) + (d₁ - d₂) := by omega
      _ = p * q₁ + p * q₂ := by rw [hq₁, hq₂]
      _ = p * (q₁ + q₂) := by ring
  rw [hsub, hq₁, hq₂, Nat.mul_div_cancel_left _ (by omega),
    Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  omega

theorem clampStep_two_eq {d : ℕ} (hd : 2 ≤ d) :
    clampStep 2 d = d - 2 ^ Nat.log 2 d := by
  by_cases h4 : d < 4
  · have h23 : d = 2 ∨ d = 3 := by omega
    rcases h23 with rfl | rfl
    · have hlog : Nat.log 2 2 = 1 := by
        rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]; omega
      simp [clampStep, hlog]
    · have hlog : Nat.log 2 3 = 1 := by
        rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]; omega
      simp [clampStep, hlog]
  · push Not at h4
    obtain ⟨_, ha1, ha2, hbp, _, hd_eq, hcl⟩ := clampStep_decomp (p := 2) (by omega) (by omega : 2 ^ 2 ≤ d)
    set L := Nat.log 2 d
    set a := d / 2 ^ L
    set b := d % 2 ^ L / 2 ^ (L - 1)
    set t := d % 2 ^ L % 2 ^ (L - 1)
    have ha_eq : a = 1 := by omega
    have hmin : min a b = b := by rw [ha_eq]; omega
    rw [hcl, hmin]
    have hd_eq' : d = 2 ^ L + (b * 2 ^ (L - 1) + t) := by
      rw [hd_eq, ha_eq, one_mul]; ring
    omega

theorem sLevelExcessRadix_two_eq {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    sLevelExcessRadix 2 d (s + 1) =
      2 ^ (Nat.log 2 d - 1) + sLevelExcessRadix 2 (d - 2 ^ Nat.log 2 d) s := by
  rw [sLevelExcessRadix_succ (by omega), clampStep_two_eq hd]
  set L := Nat.log 2 d
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ d)
  have hpow_le : 2 ^ L ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hsub : d - (d - 2 ^ L) = 2 ^ L := Nat.sub_sub_self hpow_le
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ']
  rw [hsub, hpow, Nat.mul_div_cancel_left _ (by omega)]

private lemma flatMap_replicate_zipIdx_succ_base (L : List ℕ) (p s : ℕ) :
    ((L.zipIdx (s + 1)).flatMap fun x => List.replicate x.1 (p ^ x.2)) =
    (((L.zipIdx s).flatMap fun x => List.replicate x.1 (p ^ x.2)).map (p * ·)) := by
  induction L generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.map_replicate,
      pow_succ', ih (s + 1)]

private lemma radixExpansionList_mul_add {p : ℕ} (hp : 2 ≤ p) (q r : ℕ) (hr : r < p) :
    radixExpansionList p (q * p + r) =
      List.replicate r 1 ++ (radixExpansionList p q).map (p * ·) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [zero_mul, zero_add]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [radixExpansionList]
    · unfold radixExpansionList
      rw [Nat.digits_of_lt p r (by omega) hr]
      simp
  · have hpos : 0 < q * p + r := by nlinarith
    have hmod : (q * p + r) % p = r := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (q * p + r) / p = q := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
    unfold radixExpansionList
    rw [Nat.digits_def' (by omega) hpos, hmod, hdiv, List.zipIdx_cons, List.flatMap_cons,
      pow_zero, flatMap_replicate_zipIdx_succ_base]

private lemma radixExpansionList_mul_pow_add {p : ℕ} (hp : 2 ≤ p) (K q r : ℕ) (hr : r < p ^ K) :
    radixExpansionList p (q * p ^ K + r) =
      radixExpansionList p r ++ (radixExpansionList p q).map (p ^ K * ·) := by
  induction K generalizing q r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [radixExpansionList]
  | succ K ih =>
    have hrm : r % p < p := Nat.mod_lt r (by omega)
    have hrd : r / p < p ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hr
    have hr_eq : r = (r / p) * p + r % p := by
      have := Nat.div_add_mod r p; linarith
    have hq_eq : q * p ^ (K + 1) + r = (q * p ^ K + r / p) * p + r % p := by
      rw [pow_succ]; linarith
    rw [hq_eq, radixExpansionList_mul_add hp _ _ hrm, ih q (r / p) hrd, List.map_append,
      ← List.append_assoc, ← radixExpansionList_mul_add hp (r / p) (r % p) hrm, ← hr_eq,
      List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, pow_succ', mul_assoc]

private lemma radixExpansionList_mem_le_of_lt_pow {p : ℕ} (hp : 2 ≤ p) {K t x : ℕ}
    (hK : 1 ≤ K) (ht : t < p ^ K) (hx : x ∈ radixExpansionList p t) :
    x ≤ p ^ (K - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp [radixExpansionList] at hx
  · unfold radixExpansionList at hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨⟨d, i⟩, hmem, hrep⟩
    rw [List.mem_replicate] at hrep
    rw [hrep.2]
    have hi_lt : i < (Nat.digits p t).length := by
      have h := List.mem_zipIdx hmem
      omega
    have hlen_le : ∀ (M n : ℕ), n < p ^ M → (Nat.digits p n).length ≤ M := by
      intro M
      induction M with
      | zero =>
        intro n hn
        have hn0 : n = 0 := by simp at hn; omega
        simp [hn0]
      | succ M ih =>
        intro n hn
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · rw [Nat.digits_def' (by omega) hn_pos, List.length_cons]
          have hdiv : n / p < p ^ M := by
            rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hn
          have := ih (n / p) hdiv
          omega
    have hlen := hlen_le K t ht
    exact Nat.pow_le_pow_right (by omega) (by omega)

private lemma list_sum_take_le_add_mul {L : List ℕ} {B k₁ k₂ : ℕ}
    (hB : ∀ x ∈ L, x ≤ B) (hk : k₁ ≤ k₂) :
    (L.take k₂).sum ≤ (L.take k₁).sum + (min k₂ L.length - k₁) * B := by
  induction L generalizing k₁ k₂ with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ B := hB a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≤ B := fun x hx => hB x (List.mem_cons_of_mem a hx)
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => simp
      | succ k₂ =>
        simp only [List.take_succ_cons, List.sum_cons, List.take_zero, List.sum_nil, zero_add,
          List.length_cons, Nat.sub_zero]
        have hih := ih ht (Nat.zero_le k₂)
        simp only [List.take_zero, List.sum_nil, zero_add, Nat.sub_zero] at hih
        have hmin : min (k₂ + 1) (t.length + 1) = min k₂ t.length + 1 := by omega
        rw [hmin, Nat.succ_mul]
        omega
    | succ k₁ =>
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        simp only [List.take_succ_cons, List.sum_cons, List.length_cons]
        have hih := ih ht (by omega : k₁ ≤ k₂)
        have hmin : min (k₂ + 1) (t.length + 1) - (k₁ + 1) = min k₂ t.length - k₁ := by omega
        rw [hmin]
        omega

private lemma excessRadixSum_le_clampStep_add {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    excessRadixSum p d ≤ (d - clampStep p d) / p + excessRadixSum p (clampStep p d) := by
  by_cases h1 : d < p
  · simp [clampStep, h1]
  · by_cases h2 : d < p ^ 2
    · set a := d / p
      set b := d % p
      have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hap : a < p := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
      have hbp : b < p := Nat.mod_lt d (by omega)
      have hd_eq : d = a * p + b := by
        dsimp only [a, b]; have := Nat.div_add_mod d p; linarith
      have hcl : clampStep p d = b := by simp [clampStep, h1, h2, b]
      have hsub : (d - clampStep p d) / p = a := by
        rw [hcl, hd_eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
      have hrad_a : radixExpansionList p a = List.replicate a 1 := by
        unfold radixExpansionList
        rw [Nat.digits_of_lt p a (by omega) hap]
        simp
      have hrad_d : radixExpansionList p d = List.replicate b 1 ++ List.replicate a p := by
        rw [hd_eq, radixExpansionList_mul_add hp a b hbp, hrad_a, List.map_replicate, mul_one]
      have hds_d : digitSum p d = b + a := by
        rw [← radixExpansionList_length, hrad_d, List.length_append, List.length_replicate,
          List.length_replicate]
      have hkd_le : b + a - (p - 1) ≤ b := by omega
      have hex_d : excessRadixSum p d = b + a - (p - 1) := by
        unfold excessRadixSum
        rw [hrad_d, hds_d, List.take_append_of_le_length (by simp [hkd_le]),
          List.take_replicate, min_eq_left hkd_le, List.sum_replicate, smul_eq_mul, mul_one]
      rw [hsub, hex_d]
      omega
    · push Not at h2
      obtain ⟨hL2, ha1, hap, hbp, ht_lt, hd_eq, hcl⟩ := clampStep_decomp hp h2
      set L := Nat.log p d
      set a := d / p ^ L
      set b := d % p ^ L / p ^ (L - 1)
      set t := d % p ^ L % p ^ (L - 1)
      set c := min a b
      set d' := c * p ^ (L - 1) + t
      have hpowL : p ^ L = p * p ^ (L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
      have hpowL1 : p ^ (L - 1) = p * p ^ (L - 2) := by
        rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
      have hca : c ≤ a := min_le_left a b
      have hcb : c ≤ b := min_le_right a b
      have hcp : c < p := lt_of_le_of_lt hca hap
      have hrad_a : radixExpansionList p a = List.replicate a 1 := by
        unfold radixExpansionList
        rw [Nat.digits_of_lt p a (by omega) hap]
        simp
      have hrad_ab : radixExpansionList p (a * p + b) =
          List.replicate b 1 ++ List.replicate a p := by
        rw [radixExpansionList_mul_add hp a b hbp, hrad_a, List.map_replicate, mul_one]
      have hrad_c : radixExpansionList p c = List.replicate c 1 := by
        rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
        · simp [hc0, radixExpansionList]
        · unfold radixExpansionList
          rw [Nat.digits_of_lt p c (by omega) hcp]
          simp
      have hrad_d : radixExpansionList p d =
          radixExpansionList p t ++
            (List.replicate b (p ^ (L - 1)) ++ List.replicate a (p ^ L)) := by
        have hd_rew : d = (a * p + b) * p ^ (L - 1) + t := by rw [hd_eq, hpowL]; ring
        rw [hd_rew, radixExpansionList_mul_pow_add hp (L - 1) (a * p + b) t ht_lt, hrad_ab,
          List.map_append, List.map_replicate, List.map_replicate, mul_one, mul_comm (p ^ (L - 1)) p,
          ← hpowL]
      have hrad_d' : radixExpansionList p d' =
          radixExpansionList p t ++ List.replicate c (p ^ (L - 1)) := by
        dsimp only [d']
        rw [radixExpansionList_mul_pow_add hp (L - 1) c t ht_lt, hrad_c, List.map_replicate, mul_one]
      set Lt := radixExpansionList p t
      set st := Lt.length
      have hds_d : digitSum p d = st + b + a := by
        rw [← radixExpansionList_length, hrad_d]
        simp [st, add_assoc]
      have hds_d' : digitSum p d' = st + c := by
        rw [← radixExpansionList_length, hrad_d']
        simp [st]
      set kd := st + b + a - (p - 1)
      set kd' := st + c - (p - 1)
      have hkd'_le_st : kd' ≤ st := by dsimp only [kd']; omega
      have hkd'_le_kd : kd' ≤ kd := Nat.sub_le_sub_right (by omega) (p - 1)
      have hkd_sub_le_b : kd - st ≤ b := by
        rw [Nat.sub_le_iff_le_add]
        dsimp only [kd]
        rw [Nat.sub_le_iff_le_add]
        omega
      have hex_d' : excessRadixSum p d' = (Lt.take kd').sum := by
        unfold excessRadixSum
        rw [hrad_d', hds_d', List.take_append_of_le_length hkd'_le_st]
      have hex_d : excessRadixSum p d = (Lt.take kd).sum + (kd - st) * p ^ (L - 1) := by
        unfold excessRadixSum
        rw [hrad_d, hds_d, List.take_append, List.sum_append,
          List.take_append_of_le_length (by rw [List.length_replicate]; exact hkd_sub_le_b),
          List.take_replicate, min_eq_left hkd_sub_le_b, List.sum_replicate, smul_eq_mul]
      have hLt_le : ∀ x ∈ Lt, x ≤ p ^ (L - 2) := by
        intro x hx
        have h := radixExpansionList_mem_le_of_lt_pow hp (K := L - 1) (by omega) ht_lt hx
        simpa only [show L - 1 - 1 = L - 2 by omega] using h
      have htake_le : (Lt.take kd).sum ≤ (Lt.take kd').sum + (min kd st - kd') * p ^ (L - 2) :=
        list_sum_take_le_add_mul hLt_le hkd'_le_kd
      set n₁ := min kd st - kd'
      set n₂ := kd - st
      have hn₂_le : n₂ ≤ a := by omega
      have hn₁_le : n₁ ≤ (a - n₂) + (b - c) := by omega
      have hpow_le : p ^ (L - 2) ≤ p ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsub_div : (d - d') / p = a * p ^ (L - 1) + (b - c) * p ^ (L - 2) := by
        have hdiff : d - d' = p * (a * p ^ (L - 1) + (b - c) * p ^ (L - 2)) := by
          have hb_eq : b * p ^ (L - 1) = c * p ^ (L - 1) + (b - c) * p ^ (L - 1) := by
            rw [← add_mul, Nat.add_sub_of_le hcb]
          have hd_rew : d = d' + (a * p ^ L + (b - c) * p ^ (L - 1)) := by
            dsimp only [d']; linarith [hd_eq, hb_eq]
          rw [hd_rew, Nat.add_sub_cancel_left, hpowL, hpowL1]
          ring
        rw [hdiff, Nat.mul_div_cancel_left _ (by omega)]
      have hcomb : n₁ * p ^ (L - 2) + n₂ * p ^ (L - 1) ≤
          a * p ^ (L - 1) + (b - c) * p ^ (L - 2) := by
        calc n₁ * p ^ (L - 2) + n₂ * p ^ (L - 1)
            ≤ ((a - n₂) + (b - c)) * p ^ (L - 2) + n₂ * p ^ (L - 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hn₁_le) _
          _ = (a - n₂) * p ^ (L - 2) + n₂ * p ^ (L - 1) + (b - c) * p ^ (L - 2) := by ring
          _ ≤ (a - n₂) * p ^ (L - 1) + n₂ * p ^ (L - 1) + (b - c) * p ^ (L - 2) :=
              Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow_le) _) _
          _ = ((a - n₂) + n₂) * p ^ (L - 1) + (b - c) * p ^ (L - 2) := by ring
          _ = a * p ^ (L - 1) + (b - c) * p ^ (L - 2) := by rw [Nat.sub_add_cancel hn₂_le]
      rw [hcl]
      change excessRadixSum p d ≤ (d - d') / p + excessRadixSum p d'
      rw [hex_d, hex_d', hsub_div]
      omega

/-- **Universal Monotonicity of `sLevelExcessRadix` (`ALL bases p ≥ 2, ALL d, j ≤ s`)**:
`sLevelExcessRadix p d j ≤ sLevelExcessRadix p d s` for every base `p ≥ 2`. -/
theorem sLevelExcessRadix_mono {p : ℕ} (hp : 2 ≤ p) {d j s : ℕ} (hjs : j ≤ s) :
    sLevelExcessRadix p d j ≤ sLevelExcessRadix p d s := by
  have hstep : ∀ (d' k : ℕ), sLevelExcessRadix p d' k ≤ sLevelExcessRadix p d' (k + 1) := by
    intro d' k
    induction k generalizing d' with
    | zero =>
      rw [sLevelExcessRadix_zero, sLevelExcessRadix_succ hp, sLevelExcessRadix_zero]
      exact excessRadixSum_le_clampStep_add hp d'
    | succ k ih =>
      rw [sLevelExcessRadix_succ hp, sLevelExcessRadix_succ hp]
      exact Nat.add_le_add_left (ih (clampStep p d')) _
  induction hjs with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hstep d _)

/-- Monotonicity of `sLevelExcessRadix 2 d s` in `s` (specialization of `sLevelExcessRadix_mono`). -/
theorem sLevelExcessRadix_two_mono {d j s : ℕ} (hjs : j ≤ s) :
    sLevelExcessRadix 2 d j ≤ sLevelExcessRadix 2 d s :=
  sLevelExcessRadix_mono (by omega : 2 ≤ 2) hjs

/-! ### Exact Saturation Theorem for ALL Primes `p` (in fact all bases `p ≥ 2`) -/

/-- Exact recurrence for `excessRadixSum p (p * n + (p - 1))`:
`excessRadixSum p (p * n + (p - 1)) = min (digitSum p n) (p - 1) + p * excessRadixSum p n`. -/
private lemma excessRadixSum_mul_add_sub_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    excessRadixSum p (p * n + (p - 1)) =
      min (digitSum p n) (p - 1) + p * excessRadixSum p n := by
  have hpos : 0 < p * n + (p - 1) := by omega
  have hmod : (p * n + (p - 1)) % p = p - 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (p * n + (p - 1)) / p = n := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hdig : Nat.digits p (p * n + (p - 1)) = (p - 1) :: Nat.digits p n := by
    rw [Nat.digits_def' (by omega) hpos, hmod, hdiv]
  have hds : digitSum p (p * n + (p - 1)) = (p - 1) + digitSum p n := by
    unfold digitSum
    rw [hdig, List.sum_cons]
  have hzip : ∀ (L : List ℕ) (s : ℕ),
      ((L.zipIdx (s + 1)).flatMap fun x => List.replicate x.1 (p ^ x.2)) =
      (((L.zipIdx s).flatMap fun x => List.replicate x.1 (p ^ x.2)).map (p * ·)) := by
    intro L
    induction L with
    | nil => intro s; simp
    | cons a t ih =>
      intro s
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.map_replicate,
        pow_succ', ih (s + 1)]
  have hrad : radixExpansionList p (p * n + (p - 1)) =
      List.replicate (p - 1) 1 ++ (radixExpansionList p n).map (p * ·) := by
    unfold radixExpansionList
    rw [hdig, List.zipIdx_cons, List.flatMap_cons, pow_zero, hzip (Nat.digits p n) 0]
  unfold excessRadixSum
  rw [hrad, hds, Nat.add_sub_cancel_left, List.take_append, List.sum_append,
    List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one,
    List.length_replicate, ← List.map_take]
  have hmap_sum : ∀ l : List ℕ, (l.map (p * ·)).sum = p * l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih, mul_add]
  rw [hmap_sum]

/-- Additivity of nonzero base-`p` digit count across non-overlapping blocks `q * p ^ k + r` (`r < p ^ k`). -/
private lemma nz_add_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ (k q r : ℕ), r < p ^ k →
      ((Nat.digits p (q * p ^ k + r)).filter (· ≠ 0)).length =
        ((Nat.digits p q).filter (· ≠ 0)).length + ((Nat.digits p r).filter (· ≠ 0)).length := by
  intro k
  induction k with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by simpa using hr
    simp [hr0]
  | succ k ih =>
    intro q r hr
    rcases Nat.eq_zero_or_pos (q * p ^ (k + 1) + r) with h0 | hpos
    · have hq0 : q = 0 := by
        have hpow : 0 < p ^ (k + 1) := Nat.pow_pos (by omega)
        nlinarith
      have hr0 : r = 0 := by omega
      simp [hq0, hr0]
    · have hrew : q * p ^ (k + 1) + r = p * (q * p ^ k + r / p) + r % p := by
        have hdm : p * (r / p) + r % p = r := Nat.div_add_mod r p
        rw [pow_succ']
        linarith
      have hmod : (q * p ^ (k + 1) + r) % p = r % p := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt r (by omega))]
      have hdiv : (q * p ^ (k + 1) + r) / p = q * p ^ k + r / p := by
        rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt r (by omega)), add_zero]
      have hrdiv_lt : r / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ'] at hr
        linarith
      rw [Nat.digits_def' (by omega) hpos, hmod, hdiv, List.filter_cons]
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have h0f : decide ((0 : ℕ) ≠ 0) = false := rfl
        rw [Nat.zero_mod, Nat.zero_div, h0f]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.digits_zero, List.filter_nil,
          List.length_nil, add_zero]
        simpa using ih q 0 (Nat.pow_pos (by omega))
      · rw [Nat.digits_def' (by omega) hrpos, List.filter_cons]
        have hih := ih q (r / p) hrdiv_lt
        by_cases hrm : r % p = 0
        · have hfalse : decide (r % p ≠ 0) = false := by simp [hrm]
          rw [hfalse]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hih
        · have htrue : decide (r % p ≠ 0) = true := by simp [hrm]
          rw [htrue]
          simp only [↓reduceIte, List.length_cons]
          omega

private lemma nz_add_mul_base {p : ℕ} (hp : 2 ≤ p) (q r : ℕ) (hr : r < p) :
    ((Nat.digits p (q * p + r)).filter (· ≠ 0)).length =
      ((Nat.digits p q).filter (· ≠ 0)).length + ((Nat.digits p r).filter (· ≠ 0)).length := by
  simpa only [pow_one] using nz_add_mul_pow hp 1 q r (by simpa only [pow_one] using hr)

private lemma nz_mul_base {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    ((Nat.digits p (q * p)).filter (· ≠ 0)).length =
      ((Nat.digits p q).filter (· ≠ 0)).length := by
  simpa using nz_add_mul_base hp q 0 (by omega)

private lemma nz_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ((Nat.digits p n).filter (· ≠ 0)).length = 0 ↔ n = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    have hlen : 0 < (Nat.digits p n).length := by
      rw [Nat.digits_def' (by omega) hpos]; simp
    have hlast_ne : (Nat.digits p n).getLast (List.ne_nil_of_length_pos hlen) ≠ 0 :=
      Nat.getLast_digit_ne_zero p hne
    have hmem : (Nat.digits p n).getLast (List.ne_nil_of_length_pos hlen) ∈
        (Nat.digits p n).filter (· ≠ 0) :=
      List.mem_filter.2 ⟨List.getLast_mem _, by simpa using hlast_ne⟩
    have hnil : (Nat.digits p n).filter (· ≠ 0) = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  · rintro rfl; simp

private lemma nz_pos_of_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 0 < n) :
    1 ≤ ((Nat.digits p n).filter (· ≠ 0)).length := by
  have hne : ((Nat.digits p n).filter (· ≠ 0)).length ≠ 0 := by
    intro h0
    have := (nz_eq_zero_iff hp n).1 h0
    omega
  omega

private lemma nz_of_pos_lt {p : ℕ} {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    ((Nat.digits p c).filter (· ≠ 0)).length = 1 := by
  have hdig : Nat.digits p c = [c] := Nat.digits_of_lt p c (by omega) hcp
  rw [hdig, List.filter_cons, List.filter_nil]
  have hne : c ≠ 0 := by omega
  simp [hne]

private lemma nz_base {p : ℕ} (hp : 2 ≤ p) :
    ((Nat.digits p p).filter (· ≠ 0)).length = 1 := by
  have h := nz_mul_base hp 1
  rw [one_mul, nz_of_pos_lt le_rfl (by omega)] at h
  exact h

/-- `digitSum p n = n ↔ n < p` for `2 ≤ p`. -/
private lemma digitSum_eq_self_iff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    digitSum p n = n ↔ n < p := by
  constructor
  · intro heq
    by_contra hge
    push Not at hge
    have hle_div : ∀ m : ℕ, digitSum p m ≤ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [digitSum]
        · have hsub := digitSum_sub_mod_eq_digitSum_div hp m
          have hdm := Nat.div_add_mod m p
          have hih := ih (m / p) (Nat.div_lt_self hm (by omega))
          have hmod_le : m % p ≤ digitSum p m := by
            unfold digitSum
            rw [Nat.digits_def' (by omega) hm, List.sum_cons]
            omega
          have hadd : digitSum p m = m % p + digitSum p (m / p) := by omega
          have hmul : m / p ≤ p * (m / p) := Nat.le_mul_of_pos_left _ (by omega)
          omega
    have hsub := digitSum_sub_mod_eq_digitSum_div hp n
    have hdm := Nat.div_add_mod n p
    have hdiv_pos : 1 ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hle := hle_div (n / p)
    have hmod_le : n % p ≤ digitSum p n := by
      unfold digitSum
      rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
      omega
    have hadd : digitSum p n = n % p + digitSum p (n / p) := by omega
    have hstrict : n / p < p * (n / p) := by nlinarith
    omega
  · intro hlt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digitSum]
    · unfold digitSum
      rw [Nat.digits_of_lt p n (by omega) hlt]
      simp

/-- **Base Saturation Theorem (`s = 0`)**:
For every base `p ≥ 2` and every `d : ℕ`, `excessRadixSum p d = d / p` if and only if
`d + 1` has at most one nonzero base-`p` digit. -/
theorem excessRadixSum_eq_div_iff {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    excessRadixSum p d = d / p ↔ ((Nat.digits p (d + 1)).filter (· ≠ 0)).length ≤ 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d < p
    · have hr0 : excessRadixSum p d = 0 := by
        rw [excessRadixSum_eq_zero_iff hp, (digitSum_eq_self_iff hp d).2 hd]
        omega
      have hdiv0 : d / p = 0 := Nat.div_eq_of_lt hd
      have hnz : ((Nat.digits p (d + 1)).filter (· ≠ 0)).length ≤ 1 := by
        by_cases hlt : d + 1 < p
        · rw [nz_of_pos_lt (by omega) hlt]
        · have heq : d + 1 = p := by omega
          rw [heq, nz_base hp]
      rw [hr0, hdiv0]
      exact ⟨fun _ => hnz, fun _ => rfl⟩
    · push Not at hd
      constructor
      · intro hreq
        have hr_pos : 0 < excessRadixSum p d := by
          rw [hreq]
          exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hbound := mul_excessRadixSum_add_le hp hr_pos
        have hdm := Nat.div_add_mod d p
        have hmod : d % p = p - 1 := by
          have hlt := Nat.mod_lt d (by omega : 0 < p)
          rw [hreq] at hbound
          omega
        set n := d / p
        have hn_pos : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hn_lt : n < d := Nat.div_lt_self (by omega) (by omega)
        have hd_eq : d = p * n + (p - 1) := by omega
        have hd1_eq : d + 1 = (n + 1) * p := by
          calc d + 1 = p * n + ((p - 1) + 1) := by omega
            _ = p * n + p := by rw [Nat.sub_add_cancel (by omega)]
            _ = (n + 1) * p := by ring
        have hrec := excessRadixSum_mul_add_sub_one hp n
        rw [← hd_eq, hreq] at hrec
        by_cases hds : digitSum p n ≤ p - 1
        · have hrn0 : excessRadixSum p n = 0 := (excessRadixSum_eq_zero_iff hp n).2 hds
          rw [min_eq_left hds, hrn0, mul_zero, add_zero] at hrec
          have hn_lt_p : n < p := (digitSum_eq_self_iff hp n).1 hrec.symm
          rw [hd1_eq, nz_mul_base hp (n + 1)]
          by_cases hn1 : n + 1 < p
          · rw [nz_of_pos_lt (by omega) hn1]
          · have hnp : n + 1 = p := by omega
            rw [hnp, nz_base hp]
        · push Not at hds
          rw [min_eq_right (le_of_lt hds)] at hrec
          have hrn : excessRadixSum p n = n / p := by
            have h1 : n = p * excessRadixSum p n + (p - 1) := by omega
            conv_rhs => rw [h1]
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hnz_n := (ih n hn_lt).1 hrn
          rw [hd1_eq, nz_mul_base hp (n + 1)]
          exact hnz_n
      · intro hnz
        have hmod1 : (d + 1) % p = 0 := by
          by_contra hne
          have hdiv_pos : 0 < (d + 1) / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          have hsplit : d + 1 = ((d + 1) / p) * p + (d + 1) % p := by
            have := Nat.div_add_mod (d + 1) p; linarith
          rw [hsplit, nz_add_mul_base hp _ _ (Nat.mod_lt (d + 1) (by omega))] at hnz
          have h1 := nz_pos_of_pos hp hdiv_pos
          have h2 := nz_pos_of_pos hp (Nat.pos_of_ne_zero hne)
          omega
        set n := d / p
        have hn_pos : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hn_lt : n < d := Nat.div_lt_self (by omega) (by omega)
        have hmod : d % p = p - 1 := by
          have hlt := Nat.mod_lt d (by omega : 0 < p)
          have hd1m : (d + 1) % p = (d % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
          rw [hd1m] at hmod1
          by_contra hne
          have hlt2 : d % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt2] at hmod1
          omega
        have hd_eq : d = p * n + (p - 1) := by
          have hdm : p * n + d % p = d := Nat.div_add_mod d p
          omega
        have hd1_eq : d + 1 = (n + 1) * p := by
          calc d + 1 = p * n + ((p - 1) + 1) := by omega
            _ = p * n + p := by rw [Nat.sub_add_cancel (by omega)]
            _ = (n + 1) * p := by ring
        rw [hd1_eq, nz_mul_base hp (n + 1)] at hnz
        have hrn : excessRadixSum p n = n / p := (ih n hn_lt).2 hnz
        change excessRadixSum p d = n
        rw [hd_eq, excessRadixSum_mul_add_sub_one hp n, hrn]
        by_cases hnp : n < p
        · have hds := (digitSum_eq_self_iff hp n).2 hnp
          rw [hds, Nat.div_eq_of_lt hnp, mul_zero, add_zero]
          omega
        · push Not at hnp
          have hnmod1 : (n + 1) % p = 0 := by
            by_contra hne
            have hdiv_pos : 0 < (n + 1) / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
            have hsplit : n + 1 = ((n + 1) / p) * p + (n + 1) % p := by
              have := Nat.div_add_mod (n + 1) p; linarith
            rw [hsplit, nz_add_mul_base hp _ _ (Nat.mod_lt (n + 1) (by omega))] at hnz
            have h1 := nz_pos_of_pos hp hdiv_pos
            have h2 := nz_pos_of_pos hp (Nat.pos_of_ne_zero hne)
            omega
          have hnmod : n % p = p - 1 := by
            have hlt := Nat.mod_lt n (by omega : 0 < p)
            have hn1m : (n + 1) % p = (n % p + 1) % p := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
            rw [hn1m] at hnmod1
            by_contra hne
            have hlt2 : n % p + 1 < p := by omega
            rw [Nat.mod_eq_of_lt hlt2] at hnmod1
            omega
          have hds_ge : p - 1 ≤ digitSum p n := by
            unfold digitSum
            rw [Nat.digits_def' (by omega) (by omega), List.sum_cons, hnmod]
            omega
          rw [min_eq_right hds_ge]
          have hdm := Nat.div_add_mod n p
          omega

/-- One step of `clampStep` drops `nz_p(d + 1)` by `1` whenever `nz_p(d + 1) ≥ 2`,
and preserves `nz_p(d + 1) = 1`. -/
private lemma nz_clampStep_add_one {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    ((Nat.digits p (clampStep p d + 1)).filter (· ≠ 0)).length =
      max 1 (((Nat.digits p (d + 1)).filter (· ≠ 0)).length - 1) := by
  by_cases h1 : d < p
  · simp only [clampStep, h1, ↓reduceIte]
    have hnz1 : ((Nat.digits p (d + 1)).filter (· ≠ 0)).length = 1 := by
      by_cases hlt : d + 1 < p
      · exact nz_of_pos_lt (by omega) hlt
      · have heq : d + 1 = p := by omega
        rw [heq, nz_base hp]
    omega
  · by_cases h2 : d < p ^ 2
    · simp only [clampStep, h1, h2, ↓reduceIte]
      have hdm : p * (d / p) + d % p = d := Nat.div_add_mod d p
      have hq1 : 1 ≤ d / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hqp : d / p < p := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
      by_cases hrm : d % p = p - 1
      · have hcl1 : d % p + 1 = p := by omega
        have hnz_cl : ((Nat.digits p (d % p + 1)).filter (· ≠ 0)).length = 1 := by
          rw [hcl1, nz_base hp]
        have hd1 : d + 1 = (d / p + 1) * p := by
          calc d + 1 = p * (d / p) + (d % p + 1) := by omega
            _ = p * (d / p) + p := by rw [hcl1]
            _ = (d / p + 1) * p := by ring
        have hnz_d : ((Nat.digits p (d + 1)).filter (· ≠ 0)).length = 1 := by
          rw [hd1, nz_mul_base hp (d / p + 1)]
          by_cases hqlt : d / p + 1 < p
          · exact nz_of_pos_lt (by omega) hqlt
          · have hqp' : d / p + 1 = p := by omega
            rw [hqp', nz_base hp]
        omega
      · have hrm_lt : d % p + 1 < p := by
          have := Nat.mod_lt d (by omega : 0 < p); omega
        have hnz_cl : ((Nat.digits p (d % p + 1)).filter (· ≠ 0)).length = 1 :=
          nz_of_pos_lt (by omega) hrm_lt
        have hd1 : d + 1 = (d / p) * p + (d % p + 1) := by linarith
        have hnz_d : ((Nat.digits p (d + 1)).filter (· ≠ 0)).length = 2 := by
          rw [hd1, nz_add_mul_base hp (d / p) (d % p + 1) hrm_lt,
            nz_of_pos_lt hq1 hqp, hnz_cl]
        omega
    · push Not at h2
      obtain ⟨hL2, ha1, hap, hbp, ht_lt, hd_eq, hcl⟩ := clampStep_decomp hp h2
      set L := Nat.log p d
      set a := d / p ^ L
      set b := d % p ^ L / p ^ (L - 1)
      set t := d % p ^ L % p ^ (L - 1)
      have hpowL : p ^ L = p * p ^ (L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
      rw [hcl]
      by_cases ht1 : t + 1 < p ^ (L - 1)
      · -- No carry from `t + 1` into position `L - 1`
        have hd1 : d + 1 = (a * p + b) * p ^ (L - 1) + (t + 1) := by
          rw [hd_eq, hpowL]; ring
        have hcl1 : min a b * p ^ (L - 1) + t + 1 = min a b * p ^ (L - 1) + (t + 1) := by omega
        rw [hd1, hcl1, nz_add_mul_pow hp (L - 1) (a * p + b) (t + 1) ht1,
          nz_add_mul_pow hp (L - 1) (min a b) (t + 1) ht1,
          nz_add_mul_base hp a b hbp, nz_of_pos_lt ha1 hap]
        have hnz_t : 1 ≤ ((Nat.digits p (t + 1)).filter (· ≠ 0)).length :=
          nz_pos_of_pos hp (Nat.succ_pos t)
        rcases Nat.eq_zero_or_pos b with hb0 | hbpos
        · simp only [hb0, Nat.min_zero, Nat.digits_zero, List.filter_nil, List.length_nil,
            add_zero, zero_add]
          omega
        · have hmin1 : 1 ≤ min a b := by omega
          have hminp : min a b < p := lt_of_le_of_lt (min_le_left a b) hap
          rw [nz_of_pos_lt hbpos hbp, nz_of_pos_lt hmin1 hminp]
          omega
      · -- Carry from `t + 1 = p ^ (L - 1)` into position `L - 1`
        have ht_eq : t + 1 = p ^ (L - 1) := by omega
        have hd1 : d + 1 = (a * p + (b + 1)) * p ^ (L - 1) + 0 := by
          rw [hd_eq, hpowL]; linarith
        have hcl1 : min a b * p ^ (L - 1) + t + 1 = (min a b + 1) * p ^ (L - 1) + 0 := by
          linarith
        rw [hd1, hcl1, nz_add_mul_pow hp (L - 1) (a * p + (b + 1)) 0 (Nat.pow_pos (by omega)),
          nz_add_mul_pow hp (L - 1) (min a b + 1) 0 (Nat.pow_pos (by omega))]
        simp only [Nat.digits_zero, List.filter_nil, List.length_nil, add_zero]
        by_cases hb1 : b + 1 < p
        · have hmin_le : min a b ≤ b := min_le_right a b
          have hmin_lt : min a b + 1 < p := by omega
          rw [nz_add_mul_base hp a (b + 1) hb1,
            nz_of_pos_lt ha1 hap, nz_of_pos_lt (Nat.succ_pos b) hb1,
            nz_of_pos_lt (Nat.succ_pos (min a b)) hmin_lt]
          rfl
        · have hbp1 : b + 1 = p := by omega
          have hmin_eq : min a b = a := by omega
          have hrew1 : a * p + (b + 1) = (a + 1) * p := by rw [hbp1]; ring
          rw [hrew1, nz_mul_base hp (a + 1), hmin_eq]
          by_cases ha1lt : a + 1 < p
          · rw [nz_of_pos_lt (Nat.succ_pos a) ha1lt]
            rfl
          · have hap1 : a + 1 = p := by omega
            rw [hap1, nz_base hp]
            rfl

private lemma nz_clampStep_iter_add_one {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    ((Nat.digits p ((clampStep p)^[s] d + 1)).filter (· ≠ 0)).length =
      max 1 (((Nat.digits p (d + 1)).filter (· ≠ 0)).length - s) := by
  induction s generalizing d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    have h1 := nz_pos_of_pos hp (show 0 < d + 1 by omega)
    omega
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih (clampStep p d), nz_clampStep_add_one hp d]
    have h1 := nz_pos_of_pos hp (show 0 < d + 1 by omega)
    omega

/-- **Exact Saturation Theorem (`ALL primes p`, in fact all bases `p ≥ 2`, ALL `d, s`)**:
The iterated excess `sLevelExcessRadix p d s` reaches the maximal value `d / p` if and only if
`s ≥ nz_p(d + 1) - 1`, where `nz_p(d + 1)` is the number of nonzero base-`p` digits of `d + 1`. -/
theorem sLevelExcessRadix_eq_div_iff {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    sLevelExcessRadix p d s = d / p ↔
      ((Nat.digits p (d + 1)).filter (· ≠ 0)).length - 1 ≤ s := by
  unfold sLevelExcessRadix
  dsimp only
  set d' := (clampStep p)^[s] d
  have hle : d' ≤ d := clampStep_iter_le hp d s
  obtain ⟨q, hq⟩ := dvd_sub_clampStep_iter hp d s
  have hdiv_split : d / p = (d - d') / p + d' / p := by
    have hd_eq : d = p * q + d' := by omega
    conv_lhs => rw [hd_eq]
    rw [hq, Nat.mul_add_div (by omega), Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv_split, add_right_inj, excessRadixSum_eq_div_iff hp d',
    nz_clampStep_iter_add_one hp d s]
  have h1 := nz_pos_of_pos hp (Nat.succ_pos d)
  omega

/-! ## Section 3 (Part 3): Falling-Factorial Binomial Valuation Lemma (`ALL primes p, ALL L ≥ 1, ALL 1 ≤ a < p`) -/

/-- Kummer–Legendre formula relating `padicValNat p (n.choose k)` to base-`p` digit sums. -/
private lemma padicValNat_choose_digitSum {p n k : ℕ} [hp : Fact p.Prime] (hk : k ≤ n) :
    (p - 1) * padicValNat p (n.choose k) + digitSum p n =
      digitSum p k + digitSum p (n - k) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hk
  have hch_ne : n.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  have hkf_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hnkf_ne : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero (n - k)
  have hval : padicValNat p n.factorial =
      padicValNat p (n.choose k) + padicValNat p k.factorial + padicValNat p (n - k).factorial := by
    simp only [Nat.padicValNat_def]
    rw [← hfac, Nat.multiplicity_mul (mul_ne_zero hch_ne hkf_ne) hnkf_ne,
      Nat.multiplicity_mul hch_ne hkf_ne]
  have hleg_n : (p - 1) * padicValNat p n.factorial = n - digitSum p n := by
    rw [Nat.padicValNat_def]; exact Nat.Prime.sub_one_mul_multiplicity_factorial hp.out
  have hleg_k : (p - 1) * padicValNat p k.factorial = k - digitSum p k := by
    rw [Nat.padicValNat_def]; exact Nat.Prime.sub_one_mul_multiplicity_factorial hp.out
  have hleg_nk : (p - 1) * padicValNat p (n - k).factorial = (n - k) - digitSum p (n - k) := by
    rw [Nat.padicValNat_def]; exact Nat.Prime.sub_one_mul_multiplicity_factorial hp.out
  have hle_ds : ∀ m : ℕ, digitSum p m ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [digitSum]
      · have hsub := digitSum_sub_mod_eq_digitSum_div hp.out.two_le m
        have hdm := Nat.div_add_mod m p
        have hih := ih (m / p) (Nat.div_lt_self hm hp.out.one_lt)
        have hmod_le : m % p ≤ digitSum p m := by
          unfold digitSum
          rw [Nat.digits_def' hp.out.one_lt hm, List.sum_cons]
          omega
        have hmul : m / p ≤ p * (m / p) := Nat.le_mul_of_pos_left _ hp.out.pos
        omega
  have hdn := hle_ds n
  have hdk := hle_ds k
  have hdnk := hle_ds (n - k)
  have hmul_val : (p - 1) * padicValNat p n.factorial =
      (p - 1) * padicValNat p (n.choose k) +
      (p - 1) * padicValNat p k.factorial +
      (p - 1) * padicValNat p (n - k).factorial := by
    rw [hval]; ring
  rw [hleg_n, hleg_k, hleg_nk] at hmul_val
  omega

private lemma digitSum_mul_pow {p : ℕ} (hp : 2 ≤ p) (m k : ℕ) :
    digitSum p (m * p ^ k) = digitSum p m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [digitSum]
    · have hpos : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (Nat.pow_pos (by omega))
      have hrew : m * p ^ (k + 1) = (m * p ^ k) * p := by rw [pow_succ]; ring
      unfold digitSum
      rw [Nat.digits_def' (by omega) hpos, hrew, Nat.mul_mod_left,
        Nat.mul_div_cancel _ (by omega), List.sum_cons, zero_add]
      exact ih

private lemma digitSum_add_sub_one_mul_pow {p : ℕ} (hp : 2 ≤ p) {a : ℕ}
    (ha1 : 1 ≤ a) (hap : a < p) :
    ∀ (t x : ℕ), x ≤ a * p ^ t - 1 →
      digitSum p x + digitSum p (a * p ^ t - 1 - x) = (a - 1) + t * (p - 1) := by
  intro t
  induction t with
  | zero =>
    intro x hx
    simp only [pow_zero, mul_one, zero_mul, add_zero] at hx ⊢
    rw [(digitSum_eq_self_iff hp x).2 (by omega),
      (digitSum_eq_self_iff hp (a - 1 - x)).2 (by omega)]
    omega
  | succ t ih =>
    intro x hx
    have hpow_ge : 1 ≤ a * p ^ t := Nat.mul_pos ha1 (Nat.pow_pos (by omega))
    have hpow_s : a * p ^ (t + 1) - 1 = p * (a * p ^ t - 1) + (p - 1) := by
      rw [pow_succ]
      have h1 : a * (p ^ t * p) = p * (a * p ^ t) := by ring
      rw [h1]
      have h2 : p * (a * p ^ t) = p * (a * p ^ t - 1) + p := by
        calc p * (a * p ^ t) = p * ((a * p ^ t - 1) + 1) := by rw [Nat.sub_add_cancel hpow_ge]
          _ = p * (a * p ^ t - 1) + p := by ring
      omega
    have hx_div_le : x / p ≤ a * p ^ t - 1 := by
      have hlt : x / p < a * p ^ t := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hmul : a * p ^ t * p = a * p ^ (t + 1) := by rw [pow_succ]; ring
        have hpos : 1 ≤ a * p ^ (t + 1) := Nat.mul_pos ha1 (Nat.pow_pos (by omega))
        omega
      omega
    set y := a * p ^ (t + 1) - 1 - x
    have hy_eq : y = p * (a * p ^ t - 1 - x / p) + (p - 1 - x % p) := by
      have hdm := Nat.div_add_mod x p
      have hmod := Nat.mod_lt x (by omega : 0 < p)
      have hmul : p * (x / p) + p * (a * p ^ t - 1 - x / p) = p * (a * p ^ t - 1) := by
        rw [← mul_add, Nat.add_sub_of_le hx_div_le]
      omega
    have hy_mod : y % p = p - 1 - x % p := by
      rw [hy_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hy_div : y / p = a * p ^ t - 1 - x / p := by
      have hdiv0 : (p - 1 - x % p) / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [hy_eq, Nat.mul_add_div (by omega), hdiv0, add_zero]
    have hds_split : ∀ m : ℕ, digitSum p m = m % p + digitSum p (m / p) := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [digitSum]
      · unfold digitSum
        rw [Nat.digits_def' (by omega) hm, List.sum_cons]
    rw [hds_split x, hds_split y, hy_mod, hy_div]
    have hih := ih (x / p) hx_div_le
    have hmod_lt := Nat.mod_lt x (by omega : 0 < p)
    have hsucc : (t + 1) * (p - 1) = t * (p - 1) + (p - 1) := by ring
    omega

/-- Exact `p`-adic valuation of `((a * p ^ L).choose k)` for `1 ≤ a < p`, `1 ≤ k ≤ a * p ^ L`:
`padicValNat p ((a * p ^ L).choose k) = L - padicValNat p k`. -/
theorem padicValNat_choose_mul_pow {p L a k : ℕ} [hp : Fact p.Prime]
    (ha1 : 1 ≤ a) (hap : a < p) (hk1 : 1 ≤ k) (hk2 : k ≤ a * p ^ L) :
    padicValNat p ((a * p ^ L).choose k) = L - padicValNat p k := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set v := padicValNat p k
  have hk_ne : k ≠ 0 := by omega
  have hpv_dvd : p ^ v ∣ k := by
    have hv_def : v = multiplicity p k := Nat.padicValNat_def
    rw [hv_def]
    exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
  obtain ⟨m, hm⟩ := hpv_dvd
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hnd_m : ¬ p ∣ m := by
    intro hpm
    have hdvd1 : p ^ (v + 1) ∣ k := by
      rw [hm, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) hpm
    rcases (multiplicity_dvd_iff (v + 1) k).1 hdvd1 with h0 | hle
    · exact hk_ne h0
    · have hv_def : v = multiplicity p k := Nat.padicValNat_def
      omega
  have hkum := padicValNat_choose_digitSum (p := p) (n := a * p ^ L) (k := k) hk2
  have hds_N : digitSum p (a * p ^ L) = a := by
    rw [digitSum_mul_pow hp2 a L, (digitSum_eq_self_iff hp2 a).2 hap]
  by_cases hvL : L ≤ v
  · have hsub0 : L - v = 0 := by omega
    rw [hsub0]
    have hpL_dvd_k : p ^ L ∣ k := dvd_trans (pow_dvd_pow p hvL) ⟨m, hm⟩
    obtain ⟨c, hc⟩ := hpL_dvd_k
    have hc_le : c ≤ a := by
      have h1 : p ^ L * c ≤ p ^ L * a := by linarith
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hp.out.pos)
    have hds_k : digitSum p k = c := by
      rw [hc, mul_comm, digitSum_mul_pow hp2 c L, (digitSum_eq_self_iff hp2 c).2 (by omega)]
    have hds_nk : digitSum p (a * p ^ L - k) = a - c := by
      have hrew : a * p ^ L - k = (a - c) * p ^ L := by
        rw [hc, mul_comm (p ^ L) c, Nat.sub_mul]
      rw [hrew, digitSum_mul_pow hp2 (a - c) L, (digitSum_eq_self_iff hp2 (a - c)).2 (by omega)]
    rw [hds_N, hds_k, hds_nk] at hkum
    have hmul0 : (p - 1) * padicValNat p ((a * p ^ L).choose k) = 0 := by omega
    exact (mul_eq_zero.1 hmul0).resolve_left (by omega)
  · push Not at hvL
    set t := L - v
    have ht1 : 1 ≤ t := by omega
    have hpowL : p ^ L = p ^ v * p ^ t := by rw [← pow_add, Nat.add_sub_of_le hvL.le]
    have hm_le : m ≤ a * p ^ t := by
      have h1 : p ^ v * m ≤ p ^ v * (a * p ^ t) := by
        calc p ^ v * m = k := hm.symm
          _ ≤ a * p ^ L := hk2
          _ = p ^ v * (a * p ^ t) := by rw [hpowL]; ring
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hp.out.pos)
    have hm_lt : m < a * p ^ t := by
      by_contra hge
      have hmeq : m = a * p ^ t := by omega
      apply hnd_m
      rw [hmeq]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
    have hds_k : digitSum p k = digitSum p m := by
      rw [hm, mul_comm, digitSum_mul_pow hp2 m v]
    have hds_nk : digitSum p (a * p ^ L - k) = digitSum p (a * p ^ t - m) := by
      have hrew : a * p ^ L - k = (a * p ^ t - m) * p ^ v := by
        rw [hm, hpowL]
        have h1 : a * (p ^ v * p ^ t) = (a * p ^ t) * p ^ v := by ring
        rw [h1, mul_comm (p ^ v) m, Nat.sub_mul]
      rw [hrew, digitSum_mul_pow hp2 _ v]
    have hmp_pos : 1 ≤ m % p := by
      have hne : m % p ≠ 0 := fun h0 => hnd_m (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hmp_lt : m % p < p := Nat.mod_lt m hp.out.pos
    have hpt_eq : a * p ^ t = p * (a * p ^ (t - 1)) := by
      have h1 : p ^ t = p * p ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
      rw [h1]; ring
    have hmdiv_le : m / p ≤ a * p ^ (t - 1) - 1 := by
      have hdm := Nat.div_add_mod m p
      have hpos_t1 : 1 ≤ a * p ^ (t - 1) := Nat.mul_pos ha1 (Nat.pow_pos hp.out.pos)
      have hlt : m / p < a * p ^ (t - 1) := by
        rw [Nat.div_lt_iff_lt_mul hp.out.pos]
        linarith [hm_lt, hpt_eq]
      omega
    set r := a * p ^ t - m
    have hr_eq : r = p * (a * p ^ (t - 1) - 1 - m / p) + (p - m % p) := by
      have hdm := Nat.div_add_mod m p
      have hpos_t1 : 1 ≤ a * p ^ (t - 1) := Nat.mul_pos ha1 (Nat.pow_pos hp.out.pos)
      have hmul1 : p * (a * p ^ (t - 1)) = p * (a * p ^ (t - 1) - 1) + p := by
        calc p * (a * p ^ (t - 1)) = p * ((a * p ^ (t - 1) - 1) + 1) := by
              rw [Nat.sub_add_cancel hpos_t1]
          _ = p * (a * p ^ (t - 1) - 1) + p := by ring
      have hmul2 : p * (m / p) + p * (a * p ^ (t - 1) - 1 - m / p) = p * (a * p ^ (t - 1) - 1) := by
        rw [← mul_add, Nat.add_sub_of_le hmdiv_le]
      omega
    have hr_mod : r % p = p - m % p := by
      rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hr_div : r / p = a * p ^ (t - 1) - 1 - m / p := by
      have hdiv0 : (p - m % p) / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [hr_eq, Nat.mul_add_div hp.out.pos, hdiv0, add_zero]
    have hds_split : ∀ n : ℕ, digitSum p n = n % p + digitSum p (n / p) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [digitSum]
      · unfold digitSum
        rw [Nat.digits_def' hp.out.one_lt hn, List.sum_cons]
    have hsum_mr : digitSum p m + digitSum p r = a + t * (p - 1) := by
      rw [hds_split m, hds_split r, hr_mod, hr_div]
      have hih := digitSum_add_sub_one_mul_pow hp2 ha1 hap (t - 1) (m / p) hmdiv_le
      have ht_mul : t * (p - 1) = (t - 1) * (p - 1) + (p - 1) := by
        calc t * (p - 1) = ((t - 1) + 1) * (p - 1) := by rw [Nat.sub_add_cancel ht1]
          _ = (t - 1) * (p - 1) + (p - 1) := by ring
      omega
    rw [hds_N, hds_k, hds_nk] at hkum
    have heq_mul : (p - 1) * padicValNat p ((a * p ^ L).choose k) = (p - 1) * t := by
      change (p - 1) * padicValNat p ((a * p ^ L).choose k) + a = digitSum p m + digitSum p r at hkum
      rw [hsum_mr] at hkum
      nlinarith
    exact Nat.mul_left_cancel (by omega : 0 < p - 1) heq_mul

/-! ### Valuation-Bounded Integer Polynomials & Freshman's Dream Lift -/

/-- A polynomial `F ∈ ℤ[X]` is `(p, L)`-valuation-bounded if `F.coeff 0 = 0` and
`(p : ℤ) ^ (L - 1 - padicValNat p k) ∣ F.coeff k` for every `k ≥ 1`. -/
private def IsValBounded (p L : ℕ) (F : Polynomial ℤ) : Prop :=
  F.coeff 0 = 0 ∧ ∀ k : ℕ, 1 ≤ k → (p : ℤ) ^ (L - 1 - padicValNat p k) ∣ F.coeff k

private lemma isValBounded_zero (p L : ℕ) : IsValBounded p L 0 :=
  ⟨by simp, fun _ _ => by simp⟩

private lemma isValBounded_add {p L : ℕ} {A B : Polynomial ℤ}
    (hA : IsValBounded p L A) (hB : IsValBounded p L B) : IsValBounded p L (A + B) :=
  ⟨by simp [hA.1, hB.1], fun k hk => by rw [Polynomial.coeff_add]; exact dvd_add (hA.2 k hk) (hB.2 k hk)⟩

private lemma isValBounded_C_mul {p L : ℕ} (c : ℤ) {A : Polynomial ℤ}
    (hA : IsValBounded p L A) : IsValBounded p L (Polynomial.C c * A) :=
  ⟨by simp [hA.1], fun k hk => by rw [Polynomial.coeff_C_mul]; exact dvd_mul_of_dvd_right (hA.2 k hk) c⟩

private lemma isValBounded_mul {p L : ℕ} [hp : Fact p.Prime] {A B : Polynomial ℤ}
    (hA : IsValBounded p L A) (hB : IsValBounded p L B) : IsValBounded p L (A * B) := by
  refine ⟨by simp [Polynomial.mul_coeff_zero, hA.1], fun k hk => ?_⟩
  rw [Polynomial.coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, hA.1, zero_mul]; exact dvd_zero _
  · rcases Nat.eq_zero_or_pos x.2 with h2 | h2
    · rw [h2, hB.1, mul_zero]; exact dvd_zero _
    · set v := min (padicValNat p x.1) (padicValNat p x.2)
      have hv_le_k : v ≤ padicValNat p k := by
        have hd1 : p ^ v ∣ x.1 := dvd_trans (pow_dvd_pow p (min_le_left _ _))
          (by rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl))
        have hd2 : p ^ v ∣ x.2 := dvd_trans (pow_dvd_pow p (min_le_right _ _))
          (by rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl))
        have hdk : p ^ v ∣ k := hx ▸ dvd_add hd1 hd2
        rw [Nat.padicValNat_def]
        rcases (multiplicity_dvd_iff v k).1 hdk with h0 | hle
        · omega
        · exact hle
      rcases le_total (padicValNat p x.1) (padicValNat p x.2) with hle | hle
      · have hv1 : padicValNat p x.1 ≤ padicValNat p k := by
          have : v = padicValNat p x.1 := min_eq_left hle; omega
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hA.2 x.1 h1)) _
      · have hv2 : padicValNat p x.2 ≤ padicValNat p k := by
          have : v = padicValNat p x.2 := min_eq_right hle; omega
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hB.2 x.2 h2)) _

private lemma isValBounded_pow {p L : ℕ} [hp : Fact p.Prime] {A : Polynomial ℤ}
    (hA : IsValBounded p L A) : ∀ {n : ℕ}, 1 ≤ n → IsValBounded p L (A ^ n) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hA
    · rw [pow_succ]
      exact isValBounded_mul (ih hn) hA

private lemma isValBounded_C_p_mul {p L : ℕ} {A : Polynomial ℤ}
    (hA : IsValBounded p L A) : IsValBounded p (L + 1) (Polynomial.C (p : ℤ) * A) := by
  refine ⟨by simp [hA.1], fun k hk => ?_⟩
  rw [Polynomial.coeff_C_mul]
  by_cases hlt : padicValNat p k < L
  · have hexp : L + 1 - 1 - padicValNat p k = (L - 1 - padicValNat p k) + 1 := by omega
    rw [hexp, pow_succ']
    exact mul_dvd_mul_left (p : ℤ) (hA.2 k hk)
  · have hexp : L + 1 - 1 - padicValNat p k = 0 := by omega
    rw [hexp, pow_zero]
    exact one_dvd _

private lemma isValBounded_add_pow_prime {p L : ℕ} [hp : Fact p.Prime]
    {A B : Polynomial ℤ} (hA : IsValBounded p L A) (hB : IsValBounded p L B)
    (hAp : IsValBounded p (L + 1) (A ^ p)) (hBp : IsValBounded p (L + 1) (B ^ p)) :
    IsValBounded p (L + 1) ((A + B) ^ p) := by
  rw [add_pow]
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    have := hp.out.pos
    omega
  rw [hsplit, Finset.sum_insert (by simp [hp.out.ne_zero.symm]),
    Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  refine isValBounded_add hBp (isValBounded_add hAp ?_)
  have hsum : ∀ S : Finset ℕ, (∀ r ∈ S, r ∈ Finset.Ioo 0 p) →
      IsValBounded p (L + 1) (∑ r ∈ S, A ^ r * B ^ (p - r) * (p.choose r : Polynomial ℤ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using isValBounded_zero p (L + 1)
    | @insert r T hr ih =>
      intro hmem
      rw [Finset.sum_insert hr]
      have hrI : r ∈ Finset.Ioo 0 p := hmem r (Finset.mem_insert_self r T)
      rw [Finset.mem_Ioo] at hrI
      have hpdvd : p ∣ p.choose r := by
        by_contra hnd
        have h0 := (not_dvd_choose_iff_digits_le (p := p) p r).1 hnd 0
        simp only [pow_zero, Nat.div_one, Nat.mod_self, Nat.mod_eq_of_lt hrI.2] at h0
        omega
      obtain ⟨q, hq⟩ := hpdvd
      have hterm_eq : A ^ r * B ^ (p - r) * (p.choose r : Polynomial ℤ) =
          Polynomial.C (q : ℤ) * (Polynomial.C (p : ℤ) * (A ^ r * B ^ (p - r))) := by
        rw [hq, Nat.cast_mul, ← map_natCast Polynomial.C, ← map_natCast Polynomial.C]
        ring
      have hterm : IsValBounded p (L + 1) (A ^ r * B ^ (p - r) * (p.choose r : Polynomial ℤ)) := by
        rw [hterm_eq]
        exact isValBounded_C_mul (q : ℤ)
          (isValBounded_C_p_mul (isValBounded_mul (isValBounded_pow hA hrI.1)
            (isValBounded_pow hB (by omega))))
      exact isValBounded_add hterm (ih (fun x hx => hmem x (Finset.mem_insert_of_mem hx)))
  exact hsum (Finset.Ioo 0 p) (fun _ h => h)

private lemma isValBounded_monomial_pow_prime {p L m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {c : ℤ} (hc : (p : ℤ) ^ (L - 1 - padicValNat p m) ∣ c) :
    IsValBounded p (L + 1) ((Polynomial.C c * Polynomial.X ^ m) ^ p) := by
  rw [mul_pow, ← map_pow, ← pow_mul]
  have hpm_ne : m * p ≠ 0 := mul_ne_zero (by omega) hp.out.ne_zero
  refine ⟨by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hpm_ne.symm], ?_⟩
  intro k _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hkm
  · rw [mul_one]
    have hkm' : k = p * m := by linarith
    rw [hkm']
    have hv : padicValNat p (p * m) = 1 + padicValNat p m := by
      simp only [Nat.padicValNat_def]
      have hp1 : multiplicity p p = 1 := by
        simpa only [pow_one] using Nat.multiplicity_prime_pow (p := p) 1
      rw [Nat.multiplicity_mul hp.out.ne_zero (by omega), hp1]
    rw [hv]
    have hexp : L + 1 - 1 - (1 + padicValNat p m) = L - 1 - padicValNat p m := by omega
    rw [hexp]
    exact dvd_trans hc (dvd_pow_self c hp.out.ne_zero)
  · rw [mul_zero]; exact dvd_zero _

private lemma isValBounded_pow_prime {p L : ℕ} [hp : Fact p.Prime]
    {F : Polynomial ℤ} (hF : IsValBounded p L F) :
    IsValBounded p (L + 1) (F ^ p) := by
  have hpart : ∀ N : ℕ,
      IsValBounded p L (∑ m ∈ Finset.range N, Polynomial.C (F.coeff m) * Polynomial.X ^ m) ∧
      IsValBounded p (L + 1) ((∑ m ∈ Finset.range N, Polynomial.C (F.coeff m) * Polynomial.X ^ m) ^ p) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_pow hp.out.ne_zero]
      exact ⟨isValBounded_zero p L, isValBounded_zero p (L + 1)⟩
    | succ N ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add, hF.1, map_zero, zero_mul,
          zero_pow hp.out.ne_zero]
        exact ⟨isValBounded_zero p L, isValBounded_zero p (L + 1)⟩
      · have hmon : IsValBounded p L (Polynomial.C (F.coeff N) * Polynomial.X ^ N) := by
          refine ⟨by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [Nat.ne_of_lt hN], ?_⟩
          intro k _
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with hkn
          · rw [mul_one, hkn]; exact hF.2 N hN
          · rw [mul_zero]; exact dvd_zero _
        have hmon_p := isValBounded_monomial_pow_prime (p := p) (L := L) hN (hF.2 N hN)
        exact ⟨isValBounded_add ih.1 hmon,
          isValBounded_add_pow_prime ih.1 hmon ih.2 hmon_p⟩
  have hF_eq : F = ∑ m ∈ Finset.range (F.natDegree + 1), Polynomial.C (F.coeff m) * Polynomial.X ^ m := by
    ext k
    change F.coeff k = (Polynomial.lcoeff ℤ k) _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hF_eq]
  exact (hpart (F.natDegree + 1)).2

private lemma isValBounded_of_mod_pow {p L M : ℕ} {F G : Polynomial ℤ}
    (hLM : L - 1 ≤ M) (hF0 : F.coeff 0 = 0)
    (hmod : ∀ k : ℕ, (p : ℤ) ^ M ∣ F.coeff k - G.coeff k)
    (hG : IsValBounded p L G) : IsValBounded p L F := by
  refine ⟨hF0, fun k hk => ?_⟩
  have hle : L - 1 - padicValNat p k ≤ M := by omega
  have h1 : (p : ℤ) ^ (L - 1 - padicValNat p k) ∣ F.coeff k - G.coeff k :=
    dvd_trans (pow_dvd_pow (p : ℤ) hle) (hmod k)
  have h2 := dvd_add h1 (hG.2 k hk)
  simpa only [sub_add_cancel] using h2

private lemma prod_range_mul_falling (a N : ℕ) :
    ∏ i ∈ Finset.range (a * N), (Polynomial.X - Polynomial.C (i : ℤ)) =
      ∏ j ∈ Finset.range a,
        (∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℤ))).comp
          (Polynomial.X - Polynomial.C ((j * N : ℕ) : ℤ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.succ_mul, Finset.prod_range_add]
    congr 1
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    push_cast
    rw [map_add]
    ring

private lemma isValBounded_fallingFactorial_pow {p : ℕ} [hp : Fact p.Prime] :
    ∀ {L : ℕ}, 1 ≤ L →
      IsValBounded p L (∏ i ∈ Finset.range (p ^ L), (Polynomial.X - Polynomial.C (i : ℤ))) := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro _
    set P : Polynomial ℤ := ∏ i ∈ Finset.range (p ^ (L + 1)), (Polynomial.X - Polynomial.C (i : ℤ))
    have hP0 : P.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pow_pos hp.out.pos)) ?_
      simp
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · refine ⟨hP0, fun k _ => ?_⟩
      simp
    · set PL : Polynomial ℤ := ∏ i ∈ Finset.range (p ^ L), (Polynomial.X - Polynomial.C (i : ℤ))
      have hPL : IsValBounded p L PL := ih hL
      have hPLp : IsValBounded p (L + 1) (PL ^ p) := isValBounded_pow_prime hPL
      have hmod : ∀ k : ℕ, (p : ℤ) ^ L ∣ P.coeff k - (PL ^ p).coeff k := by
        let φ : ℤ →+* ZMod (p ^ L) := Int.castRingHom (ZMod (p ^ L))
        have hmap_eq : P.map φ = (PL ^ p).map φ := by
          have hP_fact : P = ∏ j ∈ Finset.range p, PL.comp (Polynomial.X - Polynomial.C ((j * p ^ L : ℕ) : ℤ)) := by
            dsimp only [P, PL]
            rw [pow_succ', prod_range_mul_falling p (p ^ L)]
          rw [hP_fact, Polynomial.map_prod, Polynomial.map_pow]
          have hfactor : ∀ j ∈ Finset.range p,
              (PL.comp (Polynomial.X - Polynomial.C ((j * p ^ L : ℕ) : ℤ))).map φ = PL.map φ := by
            intro j _
            rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            have h0 : φ ((j * p ^ L : ℕ) : ℤ) = 0 := by
              change (((j * p ^ L : ℕ) : ℤ) : ZMod (p ^ L)) = 0
              rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
            rw [h0, map_zero, sub_zero, Polynomial.comp_X]
          rw [Finset.prod_congr rfl hfactor, Finset.prod_const, Finset.card_range]
        intro k
        have hck := congr_arg (fun Q : Polynomial (ZMod (p ^ L)) => Q.coeff k) hmap_eq
        simp only [Polynomial.coeff_map] at hck
        have hsub0 : ((P.coeff k - (PL ^ p).coeff k : ℤ) : ZMod (p ^ L)) = 0 := by
          push_cast
          exact sub_eq_zero.2 hck
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ L)).1 hsub0
        simpa only [Nat.cast_pow] using hdvd
      exact isValBounded_of_mod_pow (by omega : L + 1 - 1 ≤ L) hP0 hmod hPLp

/-- **Part 3 (Main Theorem — Falling-Factorial Binomial Valuation Lemma, ALL primes `p`,
ALL `L ≥ 1`, ALL `a ≥ 1`, ALL `k ≥ 1`)**:
`p ^ (L - 1 - padicValNat p k)` divides the `k`-th coefficient of `(X)_{a * p ^ L}`. -/
theorem padicVal_fallingFactorial_ge {p L a k : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hk1 : 1 ≤ k) :
    p ^ (L - 1 - padicValNat p k) ∣
      ((∏ i ∈ Finset.range (a * p ^ L), (Polynomial.X - Polynomial.C (i : ℤ))).coeff k).natAbs := by
  set P : Polynomial ℤ := ∏ i ∈ Finset.range (a * p ^ L), (Polynomial.X - Polynomial.C (i : ℤ))
  set PL : Polynomial ℤ := ∏ i ∈ Finset.range (p ^ L), (Polynomial.X - Polynomial.C (i : ℤ))
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.mul_pos ha1 (Nat.pow_pos hp.out.pos))) ?_
    simp
  have hPLa : IsValBounded p L (PL ^ a) := isValBounded_pow (isValBounded_fallingFactorial_pow hL) ha1
  have hmod : ∀ j : ℕ, (p : ℤ) ^ L ∣ P.coeff j - (PL ^ a).coeff j := by
    let φ : ℤ →+* ZMod (p ^ L) := Int.castRingHom (ZMod (p ^ L))
    have hmap_eq : P.map φ = (PL ^ a).map φ := by
      have hP_fact : P = ∏ r ∈ Finset.range a, PL.comp (Polynomial.X - Polynomial.C ((r * p ^ L : ℕ) : ℤ)) :=
        prod_range_mul_falling a (p ^ L)
      rw [hP_fact, Polynomial.map_prod, Polynomial.map_pow]
      have hfactor : ∀ r ∈ Finset.range a,
          (PL.comp (Polynomial.X - Polynomial.C ((r * p ^ L : ℕ) : ℤ))).map φ = PL.map φ := by
        intro r _
        rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have h0 : φ ((r * p ^ L : ℕ) : ℤ) = 0 := by
          change (((r * p ^ L : ℕ) : ℤ) : ZMod (p ^ L)) = 0
          rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [h0, map_zero, sub_zero, Polynomial.comp_X]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_const, Finset.card_range]
    intro j
    have hcj := congr_arg (fun Q : Polynomial (ZMod (p ^ L)) => Q.coeff j) hmap_eq
    simp only [Polynomial.coeff_map] at hcj
    have hsub0 : ((P.coeff j - (PL ^ a).coeff j : ℤ) : ZMod (p ^ L)) = 0 := by
      push_cast; exact sub_eq_zero.2 hcj
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ L)).1 hsub0
    simpa only [Nat.cast_pow] using hdvd
  have hP : IsValBounded p L P := isValBounded_of_mod_pow (by omega : L - 1 ≤ L) hP0 hmod hPLa
  have hZ : (p : ℤ) ^ (L - 1 - padicValNat p k) ∣ P.coeff k := hP.2 k hk1
  have hZ' : ((p ^ (L - 1 - padicValNat p k) : ℕ) : ℤ) ∣ ((P.coeff k).natAbs : ℤ) := by
    simpa only [Nat.cast_pow, Int.dvd_natAbs] using hZ
  exact_mod_cast hZ'

/-- Direct binomial-valuation form of `padicVal_fallingFactorial_ge`:
for every prime `p`, `L ≥ 1`, `1 ≤ a < p`, and `1 ≤ k ≤ a * p ^ L`,
`p ^ (padicValNat p ((a * p ^ L).choose k) - 1)` divides the `k`-th coefficient of `(X)_{a * p ^ L}`. -/
theorem padicVal_fallingFactorial_ge_choose_sub_one {p L a k : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hap : a < p) (hk1 : 1 ≤ k) (hk2 : k ≤ a * p ^ L) :
    p ^ (padicValNat p ((a * p ^ L).choose k) - 1) ∣
      ((∏ i ∈ Finset.range (a * p ^ L), (Polynomial.X - Polynomial.C (i : ℤ))).coeff k).natAbs := by
  rw [padicValNat_choose_mul_pow ha1 hap hk1 hk2, Nat.sub_right_comm]
  exact padicVal_fallingFactorial_ge hL ha1 hk1

/-! ### Scaled `p`-Local Binomial Normalization & Falling-Factorial Realization -/

/-- A polynomial `f ∈ ℚ[X]` is `p`-locally binomially normalized of degree `d` with leading
coefficient `lead ∈ ℤ_(p)` if `f(X) = ∑ k ≤ d, d.choose k * c k * X ^ k` with `c k ∈ ℤ_(p)`
and `c d = lead`. -/
def IsBinomNormalizedScaled (p d : ℕ) [Fact p.Prime] (lead : pLocalSubring p)
    (f : Polynomial ℚ) : Prop :=
  ∃ c : ℕ → pLocalSubring p, c d = lead ∧
    f = ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k

/-- Translation preserves `IsBinomNormalizedScaled` and its leading coefficient. -/
lemma IsBinomNormalizedScaled.comp_add_C {p d : ℕ} [Fact p.Prime] {lead : pLocalSubring p}
    {f : Polynomial ℚ} (hf : IsBinomNormalizedScaled p d lead f) (t : pLocalSubring p) :
    IsBinomNormalizedScaled p d lead (f.comp (Polynomial.X + Polynomial.C (t : ℚ))) := by
  rcases hf with ⟨c, hcd, rfl⟩
  let c' : ℕ → pLocalSubring p := fun j =>
    ∑ k ∈ Finset.Icc j d, (((d - j).choose (k - j) : ℕ) : pLocalSubring p) * c k * t ^ (k - j)
  refine ⟨c', ?_, ?_⟩
  · dsimp only [c']; simp [hcd]
  · rw [Polynomial.sum_comp]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k).comp
          (Polynomial.X + Polynomial.C (t : ℚ)) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (((d.choose k : ℚ) * (k.choose j : ℚ)) * (c k : ℚ) * (t : ℚ) ^ (k - j)) *
            Polynomial.X ^ j := by
      intro k _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_pow, ← map_natCast Polynomial.C]
      simp only [map_mul]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hswap : ∀ F : ℕ → ℕ → Polynomial ℚ,
        (∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (k + 1), F k j) =
        ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.Icc j d, F k j := by
      intro F
      have h1 : ∀ k ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (k + 1), F k j =
            ∑ j ∈ Finset.range (d + 1), if j ≤ k then F k j else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp only [c']
    push_cast
    rw [Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hch : d.choose k * k.choose j = d.choose j * (d - j).choose (k - j) := Nat.choose_mul hk.1
    have hchQ : (d.choose k : ℚ) * (k.choose j : ℚ) =
        (d.choose j : ℚ) * ((d - j).choose (k - j) : ℚ) := by exact_mod_cast hch
    rw [hchQ]
    congr 2
    ring

private lemma choose_mul_choose_mul_choose_add_aux {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    a.choose i * b.choose j * (a + b).choose a =
      (a + b).choose (i + j) * (i + j).choose i * (a + b - (i + j)).choose (a - i) := by
  have hne : i.factorial * (a - i).factorial * j.factorial * (b - j).factorial *
      a.factorial * b.factorial ≠ 0 := by positivity
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
  have h1 := Nat.choose_mul_factorial_mul_factorial hi
  have h2 := Nat.choose_mul_factorial_mul_factorial hj
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h3
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add hi hj)
  have h5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at h5
  have hle6 : a - i ≤ a + b - (i + j) := by omega
  have hsub6 : a + b - (i + j) - (a - i) = b - j := by omega
  have h6 := Nat.choose_mul_factorial_mul_factorial hle6
  rw [hsub6] at h6
  calc a.choose i * b.choose j * (a + b).choose a *
        (i.factorial * (a - i).factorial * j.factorial * (b - j).factorial * a.factorial * b.factorial)
      = (a.choose i * i.factorial * (a - i).factorial) *
        (b.choose j * j.factorial * (b - j).factorial) *
        ((a + b).choose a * a.factorial * b.factorial) := by ring
    _ = a.factorial * b.factorial * (a + b).factorial := by rw [h1, h2, h3]
    _ = ((a + b).choose (i + j) * (i + j).factorial * (a + b - (i + j)).factorial) *
        a.factorial * b.factorial := by rw [h4]; ring
    _ = (a + b).choose (i + j) * ((i + j).choose i * i.factorial * j.factorial) *
        ((a + b - (i + j)).choose (a - i) * (a - i).factorial * (b - j).factorial) *
        a.factorial * b.factorial := by rw [h5, h6]
    _ = (a + b).choose (i + j) * (i + j).choose i * (a + b - (i + j)).choose (a - i) *
        (i.factorial * (a - i).factorial * j.factorial * (b - j).factorial * a.factorial * b.factorial) := by
        ring

/-- Carry-free products multiply leading coefficients while preserving `IsBinomNormalizedScaled`. -/
lemma IsBinomNormalizedScaled.mul_of_not_dvd_choose {p a b : ℕ} [hp : Fact p.Prime]
    {lead₁ lead₂ : pLocalSubring p} {f g : Polynomial ℚ}
    (hf : IsBinomNormalizedScaled p a lead₁ f) (hg : IsBinomNormalizedScaled p b lead₂ g)
    (hcf : ¬ p ∣ (a + b).choose a) :
    IsBinomNormalizedScaled p (a + b) (lead₁ * lead₂) (f * g) := by
  rcases hf with ⟨cf, hcf_top, rfl⟩
  rcases hg with ⟨cg, hcg_top, rfl⟩
  have hu : IsUnit (((a + b).choose a : ℕ) : pLocalSubring p) := by
    rw [isUnit_pLocalSubring_iff, map_natCast]
    intro h0
    exact hcf ((ZMod.natCast_eq_zero_iff _ p).1 h0)
  obtain ⟨u, hu_eq⟩ := hu
  let invCh : pLocalSubring p := (u⁻¹ : (pLocalSubring p)ˣ).val
  have hinv_mul : (invCh : ℚ) * ((a + b).choose a : ℚ) = 1 := by
    have h1 : invCh * (((a + b).choose a : ℕ) : pLocalSubring p) = 1 := by
      rw [← hu_eq]; exact Units.inv_mul u
    simpa using congr_arg Subtype.val h1
  let c : ℕ → pLocalSubring p := fun k =>
    invCh * ∑ ij ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun ij => ij.1 + ij.2 = k),
      (((k.choose ij.1 * (a + b - k).choose (a - ij.1) : ℕ) : pLocalSubring p) *
        cf ij.1 * cg ij.2)
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    have hfilt : (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun ij => ij.1 + ij.2 = a + b) =
        {(a, b)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Prod.mk.injEq]
      omega
    rw [hfilt, Finset.sum_singleton, hcf_top, hcg_top]
    simp only [Nat.sub_self, Nat.choose_zero_right, mul_one, ← hu_eq]
    calc invCh * ((u : pLocalSubring p) * lead₁ * lead₂)
        = (invCh * (u : pLocalSubring p)) * (lead₁ * lead₂) := by ring
      _ = lead₁ * lead₂ := by rw [Units.inv_mul, one_mul]
  · rw [Finset.sum_mul]
    have hexpand : ∑ i ∈ Finset.range (a + 1),
        (Polynomial.C ((a.choose i : ℚ) * (cf i : ℚ)) * Polynomial.X ^ i) *
          (∑ j ∈ Finset.range (b + 1), Polynomial.C ((b.choose j : ℚ) * (cg j : ℚ)) * Polynomial.X ^ j) =
        ∑ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          Polynomial.C ((a.choose ij.1 : ℚ) * (b.choose ij.2 : ℚ) * (cf ij.1 : ℚ) * (cg ij.2 : ℚ)) *
            Polynomial.X ^ (ij.1 + ij.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, map_mul, map_mul, map_mul, map_mul, map_mul]
      ring
    rw [hexpand]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (a + b + 1))
      (g := fun ij : ℕ × ℕ => ij.1 + ij.2) (by
        intro ⟨i, j⟩ hij
        simp only [Finset.mem_product, Finset.mem_range] at hij ⊢
        omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
    rcases hij with ⟨⟨hi, hj⟩, rfl⟩
    congr 1
    have hbi := choose_mul_choose_mul_choose_add_aux (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj)
    have hbiQ : (a.choose i : ℚ) * (b.choose j : ℚ) * ((a + b).choose a : ℚ) =
        ((a + b).choose (i + j) : ℚ) * ((i + j).choose i : ℚ) *
          ((a + b - (i + j)).choose (a - i) : ℚ) := by exact_mod_cast hbi
    have hcoef : (a.choose i : ℚ) * (b.choose j : ℚ) =
        ((a + b).choose (i + j) : ℚ) * ((invCh : ℚ) *
          (((i + j).choose i : ℚ) * ((a + b - (i + j)).choose (a - i) : ℚ))) := by
      calc (a.choose i : ℚ) * (b.choose j : ℚ)
          = ((a.choose i : ℚ) * (b.choose j : ℚ)) * ((invCh : ℚ) * ((a + b).choose a : ℚ)) := by
            rw [hinv_mul, mul_one]
        _ = (invCh : ℚ) * ((a.choose i : ℚ) * (b.choose j : ℚ) * ((a + b).choose a : ℚ)) := by ring
        _ = (invCh : ℚ) * (((a + b).choose (i + j) : ℚ) * ((i + j).choose i : ℚ) *
            ((a + b - (i + j)).choose (a - i) : ℚ)) := by rw [hbiQ]
        _ = ((a + b).choose (i + j) : ℚ) * ((invCh : ℚ) *
            (((i + j).choose i : ℚ) * ((a + b - (i + j)).choose (a - i) : ℚ))) := by ring
    congr 1
    rw [hcoef]
    push_cast
    ring

private lemma int_div_nat_mem_pLocalSubring_of_multiplicity {p : ℕ} [hp : Fact p.Prime]
    {z : ℤ} {b : ℕ} (hb : b ≠ 0) (h : multiplicity p b ≤ multiplicity p z.natAbs) :
    (z : ℚ) / (b : ℚ) ∈ pLocalSubring p := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnat := nat_div_mem_pLocalSubring_of_multiplicity (p := p) hb h
    rcases Int.natAbs_eq z with hpos | hneg
    · have hq : (z : ℚ) = (z.natAbs : ℚ) := by
        simpa only [Int.cast_natCast] using congr_arg (Int.cast (R := ℚ)) hpos
      rw [hq]; exact hnat
    · have hq : (z : ℚ) = -(z.natAbs : ℚ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congr_arg (Int.cast (R := ℚ)) hneg
      rw [hq, neg_div]
      exact (pLocalSubring p).neg_mem hnat

/-- **`p`-Local Binomial Normalization of `p * (X)_{a * p ^ L}`**:
For every prime `p`, `L ≥ 1`, and `1 ≤ a < p`, `p * ∏ i < a * p ^ L, (X - i)` is
`p`-locally binomially normalized of degree `a * p ^ L` with leading coefficient `p`. -/
theorem isBinomNormalized_p_mul_fallingFactorial {p L a : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hap : a < p) :
    IsBinomNormalizedScaled p (a * p ^ L) (p : pLocalSubring p)
      (Polynomial.C (p : ℚ) *
        ∏ i ∈ Finset.range (a * p ^ L), (Polynomial.X - Polynomial.C (i : ℚ))) := by
  set N := a * p ^ L
  set P : Polynomial ℤ := ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℤ))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = N := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have hP_top : P.coeff N = 1 := by
    rw [← hP_deg]
    exact hP_monic.leadingCoeff
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.mul_pos ha1 (Nat.pow_pos hp.out.pos))) ?_
    simp
  have hmem : ∀ k : ℕ, ((p : ℤ) * P.coeff k : ℚ) / (N.choose k : ℚ) ∈ pLocalSubring p := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [hP0]
    · by_cases hkN : k ≤ N
      · have hch_ne : N.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkN)
        have hch_val : multiplicity p (N.choose k) = L - padicValNat p k := by
          rw [← Nat.padicValNat_def]
          exact padicValNat_choose_mul_pow ha1 hap (Nat.pos_of_ne_zero hk0) hkN
        have hcoeff_dvd : p ^ (L - 1 - padicValNat p k) ∣ (P.coeff k).natAbs :=
          padicVal_fallingFactorial_ge hL ha1 (Nat.pos_of_ne_zero hk0)
        have hmul_dvd : p ^ (L - padicValNat p k) ∣ ((p : ℤ) * P.coeff k).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          by_cases hlt : padicValNat p k < L
          · have hexp : L - padicValNat p k = (L - 1 - padicValNat p k) + 1 := by omega
            rw [hexp, pow_succ']
            exact Nat.mul_dvd_mul_left p hcoeff_dvd
          · have hexp : L - padicValNat p k = 0 := by omega
            rw [hexp, pow_zero]
            exact one_dvd _
        by_cases hpk0 : (p : ℤ) * P.coeff k = 0
        · have hq0 : ((p : ℤ) * P.coeff k : ℚ) = 0 := by exact_mod_cast hpk0
          rw [hq0, zero_div]
          exact (pLocalSubring p).zero_mem
        · have habs_ne : ((p : ℤ) * P.coeff k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hpk0
          have hmult : multiplicity p (N.choose k) ≤ multiplicity p ((p : ℤ) * P.coeff k).natAbs := by
            rw [hch_val]
            rcases (multiplicity_dvd_iff _ _).1 hmul_dvd with h0 | hle
            · exact absurd h0 habs_ne
            · exact hle
          simpa only [Int.cast_mul, Int.cast_natCast] using
            int_div_nat_mem_pLocalSubring_of_multiplicity (p := p) hch_ne hmult
      · push Not at hkN
        rw [Nat.choose_eq_zero_of_lt hkN]
        simp
  let c : ℕ → pLocalSubring p := fun k =>
    ⟨((p : ℤ) * P.coeff k : ℚ) / (N.choose k : ℚ), hmem k⟩
  refine ⟨c, ?_, ?_⟩
  · apply Subtype.ext
    change ((p : ℤ) * P.coeff N : ℚ) / (N.choose N : ℚ) = (p : ℚ)
    simp [hP_top]
  · have hPmap : P.map (Int.castRingHom ℚ) =
        ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℚ)) := by
      dsimp only [P]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [← hPmap]
    ext k
    change (Polynomial.C (p : ℚ) * P.map (Int.castRingHom ℚ)).coeff k =
      (Polynomial.lcoeff ℚ k) _
    rw [map_sum, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · have hch_ne : (N.choose k : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.1 hk)))
      change (p : ℚ) * (P.coeff k : ℚ) =
        (N.choose k : ℚ) * (((p : ℤ) * P.coeff k : ℚ) / (N.choose k : ℚ))
      push_cast
      rw [mul_div_cancel₀ _ hch_ne]
    · have hdeg_lt : P.natDegree < k := by rw [hP_deg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
      simp

/-! ## Section 4 (Part 4): Complete `p = 2` Valuation Staircase & `s`-Level Fixed-Divisor Theorem -/

/-- The `s`-level precision exponent `F_{p,d}(s) = s + v_p((p * r_p(d, s))!)`. -/
def sLevelPrecisionExp (p d s : ℕ) : ℕ :=
  s + padicValNat p (Nat.factorial (p * sLevelExcessRadix p d s))

theorem sLevelPrecisionExp_zero {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    sLevelPrecisionExp p d 0 = shiftPrecisionExp p d := by
  unfold sLevelPrecisionExp
  rw [zero_add, sLevelExcessRadix_zero, shiftPrecisionExp_eq_padicValNat_factorial]

/-- For every prime `p` and every `d : ℕ`, `v_p((p * (d / p))!) = v_p(d!)`. -/
private lemma padicValNat_factorial_mul_div {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    padicValNat p (Nat.factorial (p * (d / p))) = padicValNat p (Nat.factorial d) := by
  have hstep : ∀ (q r : ℕ), r < p →
      padicValNat p (Nat.factorial (p * q + r)) = padicValNat p (Nat.factorial (p * q)) := by
    intro q r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r < p := by omega
      have hnot_dvd : ¬ p ∣ p * q + r + 1 := by
        intro hdvd
        have hmod : (p * q + r + 1) % p = 0 := Nat.dvd_iff_mod_eq_zero.1 hdvd
        have hmod' : (p * q + (r + 1)) % p = r + 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [add_assoc] at hmod
        omega
      have hval0 : multiplicity p (p * q + r + 1) = 0 :=
        multiplicity_eq_zero_of_not_dvd hnot_dvd
      have hrew : p * q + (r + 1) = (p * q + r) + 1 := by omega
      simp only [Nat.padicValNat_def]
      rw [hrew, Nat.factorial_succ,
        Nat.multiplicity_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
        hval0, zero_add]
      simpa only [Nat.padicValNat_def] using ih hr'
  have hd_eq : p * (d / p) + d % p = d := Nat.div_add_mod d p
  conv_rhs => rw [← hd_eq]
  exact (hstep (d / p) (d % p) (Nat.mod_lt d hp.out.pos)).symm

/-- **Universal Saturation Upper Bound (`ALL primes p, ALL d, s` with `nz_p(d + 1) - 1 ≤ s`)**:
Throughout the saturation regime `nz_p(d + 1) - 1 ≤ s`, `sLevelExcessRadix p d s = d / p` and
`sLevelPrecisionExp p d s = s + v_p(d!)`, so `not_hasSLevelFixedDivisor_polya` yields the exact
upper bound `¬ HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s + 1)`. -/
theorem not_hasSLevelFixedDivisor_saturated_succ {p d s : ℕ} [hp : Fact p.Prime]
    (hsat : ((Nat.digits p (d + 1)).filter (· ≠ 0)).length - 1 ≤ s) :
    ¬ HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s + 1) := by
  have hr : sLevelExcessRadix p d s = d / p :=
    (sLevelExcessRadix_eq_div_iff hp.out.two_le d s).2 hsat
  have hE : sLevelPrecisionExp p d s = s + padicValNat p d.factorial := by
    unfold sLevelPrecisionExp
    rw [hr, padicValNat_factorial_mul_div]
  rw [hE]
  exact not_hasSLevelFixedDivisor_polya

/-! ### Section 4A: `p = 2` `s`-Level `ℤ_(2)` Vanishing Realization & Lower Bound -/

/-- Falling-factorial divisibility over any characteristic-zero integral domain `R`. -/
private lemma prod_X_sub_nat_dvd_of_eval_zero_aux {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (N : ℕ) (F : Polynomial R) (hvan : ∀ n ∈ Finset.range N, F.eval (n : R) = 0) :
    (∏ n ∈ Finset.range N, (Polynomial.X - Polynomial.C (n : R))) ∣ F := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨Q, hQ⟩ := ih (fun n hn =>
      hvan n (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hn))))
    have hFN : F.eval (N : R) = 0 := hvan N (Finset.mem_range.2 (Nat.lt_succ_self N))
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hFN
    have hprod_ne : ∏ n ∈ Finset.range N, (Polynomial.X - Polynomial.C (n : R)).eval (N : R) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro n hn
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [sub_ne_zero]
      exact Nat.cast_injective.ne (Nat.ne_of_gt (Finset.mem_range.1 hn))
    have hQN : Q.IsRoot (N : R) := (mul_eq_zero.1 hFN).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.2 hQN
    exact ⟨Q', by rw [Finset.prod_range_succ, mul_assoc, ← hQ', hQ]⟩

/-- **Part 4A (`2`-Local `s`-Level Vanishing Realization, ALL `d, s : ℕ`)**:
For every `d, s : ℕ`, there exist `c : ℕ → ℤ_(2)` with `c d = 2 ^ s` and a polynomial
`G ∈ ℤ_(2)[X]` vanishing on `{0, 1, …, 2 * sLevelExcessRadix 2 d s - 1}` such that
`2 ^ s * G(X) = ∑ k ≤ d, d.choose k * c k * X ^ k`. -/
theorem exists_sLevel_localization_vanishing_two (d s : ℕ) :
    ∃ (c : ℕ → pLocalSubring 2) (G : Polynomial (pLocalSubring 2)),
      c d = (2 : pLocalSubring 2) ^ s ∧
      (∀ n ∈ Finset.range (2 * sLevelExcessRadix 2 d s), G.eval (n : pLocalSubring 2) = 0) ∧
      Polynomial.C ((2 : ℚ) ^ s) * G.map (pLocalSubring 2).subtype =
        ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s generalizing d with
  | zero =>
    obtain ⟨c, hcd, hvan⟩ := exists_localization_vanishing_binomPoly_two d
    let G : Polynomial (pLocalSubring 2) :=
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (((d.choose k : ℕ) : pLocalSubring 2) * c k) * Polynomial.X ^ k
    have hGmap : G.map (pLocalSubring 2).subtype =
        ∑ k ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k := by
      dsimp only [G]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp
    refine ⟨c, G, by simpa using hcd, fun n hn => ?_, by simp [hGmap]⟩
    rw [sLevelExcessRadix_zero] at hn
    apply Subtype.ext
    change (pLocalSubring 2).subtype (G.eval (n : pLocalSubring 2)) = 0
    rw [← Polynomial.eval_map_apply, hGmap]
    simpa using hvan n hn
  | succ s ih =>
    by_cases hd2 : d < 2
    · have hr0 : sLevelExcessRadix 2 d (s + 1) = 0 := by
        have hiter : ∀ k : ℕ, (clampStep 2)^[k] d = d := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk => rw [Function.iterate_succ_apply', ihk]; simp [clampStep, hd2]
        unfold sLevelExcessRadix
        dsimp only
        rw [hiter, Nat.sub_self, Nat.zero_div, zero_add]
        rw [excessRadixSum_eq_zero_iff (by omega)]
        interval_cases d <;> simp [digitSum]
      let c : ℕ → pLocalSubring 2 := fun k => if k = d then (2 : pLocalSubring 2) ^ (s + 1) else 0
      let G : Polynomial (pLocalSubring 2) := Polynomial.X ^ d
      refine ⟨c, G, by simp [c], fun n hn => by simp [hr0] at hn, ?_⟩
      dsimp only [G, c]
      rw [Polynomial.map_pow, Polynomial.map_X, Finset.sum_eq_single d]
      · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, SubmonoidClass.coe_pow]
        change Polynomial.C ((2 : ℚ) ^ (s + 1)) * Polynomial.X ^ d =
          Polynomial.C (((2 : pLocalSubring 2) : ℚ) ^ (s + 1)) * Polynomial.X ^ d
        rfl
      · intro k _ hkd; simp [hkd]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) hnot
    · push Not at hd2
      set L := Nat.log 2 d
      have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ d)
      set B := 2 ^ L
      set d' := d - B
      have hB_le : B ≤ d := Nat.pow_log_le_self 2 (by omega)
      have hd_eq : d = B + d' := (Nat.add_sub_of_le hB_le).symm
      have hd'_lt : d' < B := by
        have hlt : d < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) d
        rw [pow_succ'] at hlt
        omega
      have hcf : ¬ 2 ∣ (B + d').choose B := by
        rw [not_dvd_choose_iff_digits_le]
        intro i
        have hdiv : ∀ x < B, (B + x) / 2 ^ i % 2 = (if i = L then 1 else 0) + x / 2 ^ i % 2 := by
          intro x hx
          by_cases hi : i < L
          · have hsplit : B = 2 ^ i * 2 ^ (L - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
            have hdiv1 : (B + x) / 2 ^ i = 2 ^ (L - i) + x / 2 ^ i := by
              rw [hsplit, Nat.mul_add_div (Nat.pow_pos (by omega))]
            have hdvd2 : 2 ∣ 2 ^ (L - i) := dvd_pow_self 2 (by omega)
            obtain ⟨q, hq⟩ := hdvd2
            have hne : i ≠ L := by omega
            rw [hdiv1, hq, Nat.mul_add_mod, ite_eq_right_iff.2 (fun h => absurd h hne), zero_add]
          · by_cases hiL : i = L
            · subst hiL
              rw [ite_eq_left_iff.2 (fun h => absurd rfl h), Nat.div_eq_of_lt hx, Nat.zero_mod, add_zero]
              have hdiv1 : (B + x) / B = 1 := by
                have h1 : B + x = B * 1 + x := by ring
                rw [h1, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hx, add_zero]
              rw [hdiv1]
            · have hge : L + 1 ≤ i := by omega
              have hlt1 : B + x < 2 ^ i := by
                have h1 : B + x < 2 ^ (L + 1) := by rw [pow_succ']; omega
                exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge)
              have hlt2 : x < 2 ^ i := lt_of_le_of_lt (Nat.le_add_left x B) hlt1
              rw [ite_eq_right_iff.2 (fun h => absurd h hiL), Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
        have h1 := hdiv d' hd'_lt
        have h2 := hdiv 0 (Nat.pow_pos (by omega))
        simp only [add_zero, Nat.zero_div, Nat.zero_mod] at h2
        omega
      -- Part 3 gives `IsBinomNormalizedScaled 2 B 2 (C 2 * (X)_B)`
      have hFB_norm : IsBinomNormalizedScaled 2 B (2 : pLocalSubring 2)
          (Polynomial.C (2 : ℚ) * ∏ i ∈ Finset.range B, (Polynomial.X - Polynomial.C (i : ℚ))) := by
        simpa only [one_mul, Nat.cast_ofNat] using
          isBinomNormalized_p_mul_fallingFactorial (p := 2) (L := L) (a := 1) hL1 le_rfl (by omega)
      -- IH on `(d', s)`
      obtain ⟨c', G', hc'd', hG'van, hG'eq⟩ := ih d'
      let G'_shift : Polynomial (pLocalSubring 2) :=
        G'.comp (Polynomial.X + Polynomial.C (-(B : pLocalSubring 2)))
      have hG'_norm : IsBinomNormalizedScaled 2 d' ((2 : pLocalSubring 2) ^ s)
          (Polynomial.C ((2 : ℚ) ^ s) * G'.map (pLocalSubring 2).subtype) :=
        ⟨c', hc'd', hG'eq⟩
      have hG'_shift_map :
          Polynomial.C ((2 : ℚ) ^ s) * G'_shift.map (pLocalSubring 2).subtype =
          (Polynomial.C ((2 : ℚ) ^ s) * G'.map (pLocalSubring 2).subtype).comp
            (Polynomial.X + Polynomial.C ((-(B : pLocalSubring 2) : pLocalSubring 2) : ℚ)) := by
        dsimp only [G'_shift]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.map_comp, Polynomial.map_add,
          Polynomial.map_X, Polynomial.map_C]
        rfl
      have hG'_shift_norm : IsBinomNormalizedScaled 2 d' ((2 : pLocalSubring 2) ^ s)
          (Polynomial.C ((2 : ℚ) ^ s) * G'_shift.map (pLocalSubring 2).subtype) := by
        rw [hG'_shift_map]
        exact hG'_norm.comp_add_C (-(B : pLocalSubring 2))
      have hprod_norm : IsBinomNormalizedScaled 2 (B + d')
          ((2 : pLocalSubring 2) * (2 : pLocalSubring 2) ^ s)
          ((Polynomial.C (2 : ℚ) * ∏ i ∈ Finset.range B, (Polynomial.X - Polynomial.C (i : ℚ))) *
            (Polynomial.C ((2 : ℚ) ^ s) * G'_shift.map (pLocalSubring 2).subtype)) :=
        hFB_norm.mul_of_not_dvd_choose hG'_shift_norm hcf
      rw [← hd_eq, ← pow_succ'] at hprod_norm
      rcases hprod_norm with ⟨c, hcd, hceq⟩
      let G : Polynomial (pLocalSubring 2) :=
        (∏ i ∈ Finset.range B, (Polynomial.X - Polynomial.C (i : pLocalSubring 2))) * G'_shift
      refine ⟨c, G, hcd, ?_, ?_⟩
      · intro n hn
        rw [Finset.mem_range, sLevelExcessRadix_two_eq hd2 s] at hn
        change n < 2 * (2 ^ (L - 1) + sLevelExcessRadix 2 d' s) at hn
        have hB2 : 2 * 2 ^ (L - 1) = B := by
          dsimp only [B]
          conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_succ']
        have hn_lt : n < B + 2 * sLevelExcessRadix 2 d' s := by
          have : 2 * (2 ^ (L - 1) + sLevelExcessRadix 2 d' s) = B + 2 * sLevelExcessRadix 2 d' s := by
            linarith [hB2]
          omega
        dsimp only [G]
        rw [Polynomial.eval_mul]
        by_cases hnB : n < B
        · rw [Polynomial.eval_prod]
          have h0 : ∏ i ∈ Finset.range B,
              (Polynomial.X - Polynomial.C (i : pLocalSubring 2)).eval (n : pLocalSubring 2) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.2 hnB) (by simp)
          rw [h0, zero_mul]
        · push Not at hnB
          have hshift_eq : G'_shift.eval (n : pLocalSubring 2) = G'.eval ((n - B : ℕ) : pLocalSubring 2) := by
            dsimp only [G'_shift]
            rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
            congr 1
            apply Subtype.ext
            change (n : ℚ) + -(B : ℚ) = ((n - B : ℕ) : ℚ)
            rw [Nat.cast_sub hnB]
            ring
          rw [hshift_eq, hG'van (n - B) (Finset.mem_range.2 (by omega)), mul_zero]
      · dsimp only [G]
        rw [Polynomial.map_mul, Polynomial.map_prod]
        have hprod_map : (∏ i ∈ Finset.range B,
              (Polynomial.X - Polynomial.C (i : pLocalSubring 2)).map (pLocalSubring 2).subtype) =
            ∏ i ∈ Finset.range B, (Polynomial.X - Polynomial.C (i : ℚ)) := by
          refine Finset.prod_congr rfl fun i _ => by simp
        rw [hprod_map, ← hceq, pow_succ', map_mul]
        ring

/-- **Part 4A (`p = 2` `s`-Level Fixed-Divisor Lower Bound, ALL `d, s : ℕ`)**:
`sLevelPrecisionExp 2 d s = s + v_2((2 * sLevelExcessRadix 2 d s)!)` is always achievable. -/
theorem hasSLevelFixedDivisor_two_lower (d s : ℕ) :
    HasSLevelFixedDivisor 2 d s (sLevelPrecisionExp 2 d s) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N := 2 * sLevelExcessRadix 2 d s
  set V := padicValNat 2 N.factorial
  set M := sLevelPrecisionExp 2 d s
  have hM_eq : M = s + V := rfl
  obtain ⟨cLoc, G, hcLoc_d, hGvan, hGeq⟩ := exists_sLevel_localization_vanishing_two d s
  obtain ⟨Q, hQ⟩ := prod_X_sub_nat_dvd_of_eval_zero_aux N G hGvan
  let Floc : Polynomial (pLocalSubring 2) :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (((d.choose k : ℕ) : pLocalSubring 2) * cLoc k) * Polynomial.X ^ k
  have hFloc_eq : Floc = Polynomial.C ((2 : pLocalSubring 2) ^ s) * G := by
    apply Polynomial.map_injective (pLocalSubring 2).subtype Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C]
    have hFloc_map : Floc.map (pLocalSubring 2).subtype =
        ∑ k ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose k : ℚ) * (cLoc k : ℚ)) * Polynomial.X ^ k := by
      dsimp only [Floc]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]; simp
    rw [hFloc_map, ← hGeq]
    congr 1
  have hFloc_dvd : ∀ x : ℤ, ((2 : pLocalSubring 2) ^ M) ∣ Floc.eval (x : pLocalSubring 2) := by
    intro x
    rw [hFloc_eq, hQ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_prod]
    have hprod_eq : ∏ n ∈ Finset.range N,
          (Polynomial.X - Polynomial.C (n : pLocalSubring 2)).eval (x : pLocalSubring 2) =
        ((∏ n ∈ Finset.range N, (x - (n : ℤ)) : ℤ) : pLocalSubring 2) := by
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun n _ => by simp
    rw [hprod_eq]
    have hfac_dvd_prod : ((N.factorial : ℕ) : pLocalSubring 2) ∣
        ((∏ n ∈ Finset.range N, (x - (n : ℤ)) : ℤ) : pLocalSubring 2) := by
      obtain ⟨q, hq⟩ := factorial_dvd_prod_int_sub N x
      exact ⟨(q : pLocalSubring 2), by rw [hq]; push_cast; rfl⟩
    have h2V_dvd_fac : ((2 : pLocalSubring 2) ^ V) ∣ ((N.factorial : ℕ) : pLocalSubring 2) := by
      have hnat : 2 ^ V ∣ N.factorial := by
        dsimp only [V]
        rw [Nat.padicValNat_def]
        exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
      obtain ⟨q, hq⟩ := hnat
      exact ⟨(q : pLocalSubring 2), by rw [hq]; push_cast; rfl⟩
    rw [hM_eq, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left (dvd_trans h2V_dvd_fac hfac_dvd_prod) _)
  let cInt : ℕ → ℤ := fun k =>
    if k = d then (2 : ℤ) ^ s else Classical.choose (exists_int_sub_dvd_pow (cLoc k) M)
  have hcInt_d : cInt d = (2 : ℤ) ^ s := by simp [cInt]
  have hcInt_approx : ∀ k : ℕ, ((2 : pLocalSubring 2) ^ M) ∣ (cLoc k - (cInt k : pLocalSubring 2)) := by
    intro k
    by_cases hkd : k = d
    · subst hkd
      rw [hcLoc_d, hcInt_d]
      have hcast : (((2 : ℤ) ^ s : ℤ) : pLocalSubring 2) = (2 : pLocalSubring 2) ^ s := by
        push_cast; rfl
      rw [hcast, sub_self]
      exact dvd_zero _
    · simp only [cInt, ite_eq_right_iff.2 (fun h => absurd h hkd)]
      exact Classical.choose_spec (exists_int_sub_dvd_pow (cLoc k) M)
  refine ⟨cInt, ?_, ?_, fun x => ?_⟩
  · rw [hcInt_d]
    intro hdvd
    have hnat : 2 ^ (s + 1) ∣ 2 ^ s := by exact_mod_cast hdvd
    have hle : 2 ^ (s + 1) ≤ 2 ^ s := Nat.le_of_dvd (Nat.pow_pos (by omega)) hnat
    have hlt : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self s)
    omega
  · rw [hcInt_d]
    exact dvd_refl _
  · apply intCast_dvd_pow_of_pLocalSubring (p := 2)
    have hdiff : Floc.eval (x : pLocalSubring 2) -
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cInt k * x ^ k : ℤ) : pLocalSubring 2) =
        ∑ k ∈ Finset.range (d + 1),
          (((d.choose k : ℕ) : pLocalSubring 2) * (x : pLocalSubring 2) ^ k) *
            (cLoc k - (cInt k : pLocalSubring 2)) := by
      dsimp only [Floc]
      change Polynomial.evalRingHom (x : pLocalSubring 2) _ - _ = _
      rw [map_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      ring
    have hdiff_dvd : ((2 : pLocalSubring 2) ^ M) ∣
        Floc.eval (x : pLocalSubring 2) -
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cInt k * x ^ k : ℤ) : pLocalSubring 2) := by
      rw [hdiff]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hcInt_approx k) _
    have hres := dvd_sub (hFloc_dvd x) hdiff_dvd
    rw [sub_sub_cancel] at hres
    simpa only [Nat.cast_ofNat] using hres

/-! ### Section 4B: Pure `𝔽_2[X]` Vanishing Lemma (`pure_F2_vanishing_lemma`) -/

/-- Binary leading-ones split for any `d ≥ 2`: either `d + 1 = 2 ^ (Nat.log 2 d + 1)`,
or `d = (2 ^ m - 1) * 2 ^ q + d_rem` with `1 ≤ m`, `1 ≤ q`, and `d_rem < 2 ^ (q - 1)`. -/
private lemma leading_ones_split_two :
    ∀ L d : ℕ, 1 ≤ L → 2 ^ L ≤ d → d < 2 ^ (L + 1) →
      d + 1 = 2 ^ (L + 1) ∨
        ∃ m q d_rem : ℕ, 1 ≤ m ∧ 1 ≤ q ∧ m + q = L + 1 ∧ d_rem < 2 ^ (q - 1) ∧
          d = (2 ^ m - 1) * 2 ^ q + d_rem := by
  intro L
  induction L with
  | zero => intro _ h; omega
  | succ L ih =>
    intro d _ hlo hhi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · -- `L = 0`, so `2 ≤ d < 4`
      have h23 : d = 2 ∨ d = 3 := by omega
      rcases h23 with rfl | rfl
      · exact Or.inr ⟨1, 1, 0, le_rfl, le_rfl, rfl, by omega, by omega⟩
      · exact Or.inl (by omega)
    · set d' := d - 2 ^ (L + 1)
      have hd'_lt : d' < 2 ^ (L + 1) := by rw [pow_succ'] at hhi; omega
      by_cases hlow : d' < 2 ^ L
      · exact Or.inr ⟨1, L + 1, d', le_rfl, by omega, by omega, by simpa using hlow, by omega⟩
      · push Not at hlow
        rcases ih d' hL hlow hd'_lt with hall | ⟨m, q, d_rem, hm1, hq1, hmq, hdrem_lt, hd'_eq⟩
        · left
          have hpow : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by rw [pow_succ']; ring
          omega
        · right
          refine ⟨m + 1, q, d_rem, by omega, hq1, by omega, hdrem_lt, ?_⟩
          have hpow_mq : 2 ^ (L + 1) = 2 ^ m * 2 ^ q := by rw [← pow_add, hmq]
          have hpow_m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
          have hsub : (2 ^ (m + 1) - 1) * 2 ^ q = 2 ^ m * 2 ^ q + (2 ^ m - 1) * 2 ^ q := by
            rw [pow_succ']
            have h1 : 2 * 2 ^ m - 1 = 2 ^ m + (2 ^ m - 1) := by omega
            rw [h1, add_mul]
          omega

private lemma digitSum_two_add_mul_pow (q x r : ℕ) (hr : r < 2 ^ q) :
    digitSum 2 (x * 2 ^ q + r) = digitSum 2 x + digitSum 2 r := by
  induction q generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    simp [hr0, digitSum]
  | succ q ih =>
    rcases Nat.eq_zero_or_pos (x * 2 ^ (q + 1) + r) with h0 | hpos
    · have hx0 : x = 0 := by
        have hp : 0 < 2 ^ (q + 1) := Nat.pow_pos (by omega)
        nlinarith
      have hr0 : r = 0 := by omega
      simp [hx0, hr0, digitSum]
    · have hrew : x * 2 ^ (q + 1) + r = 2 * (x * 2 ^ q + r / 2) + r % 2 := by
        have hdm := Nat.div_add_mod r 2
        rw [pow_succ']
        linarith
      have hmod : (x * 2 ^ (q + 1) + r) % 2 = r % 2 := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt r (by omega))]
      have hdiv : (x * 2 ^ (q + 1) + r) / 2 = x * 2 ^ q + r / 2 := by
        rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt r (by omega)), add_zero]
      have hrdiv_lt : r / 2 < 2 ^ q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ'] at hr
        linarith
      have hds_split : ∀ n : ℕ, digitSum 2 n = n % 2 + digitSum 2 (n / 2) := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [digitSum]
        · unfold digitSum
          rw [Nat.digits_def' (by omega) hn, List.sum_cons]
      rw [hds_split (x * 2 ^ (q + 1) + r), hmod, hdiv, ih (r / 2) hrdiv_lt, hds_split r]
      omega

private lemma digitSum_two_pow_sub_one (m : ℕ) : digitSum 2 (2 ^ m - 1) = m := by
  have h := digitSum_add_sub_one_mul_pow (p := 2) (by omega) (a := 1) le_rfl (by omega) m 0 (Nat.zero_le _)
  simpa [digitSum] using h

private lemma log_two_leading_ones {m q d_rem : ℕ} (hm : 1 ≤ m) (hdrem : d_rem < 2 ^ q) :
    Nat.log 2 ((2 ^ m - 1) * 2 ^ q + d_rem) = m - 1 + q := by
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by
    have : 1 ≤ 2 ^ m - 1 := by
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    nlinarith⟩)]
  have h1 : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
    have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have h2 : 2 ^ (m - 1 + q) ≤ (2 ^ m - 1) * 2 ^ q := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ h1
  have h3 : (2 ^ m - 1) * 2 ^ q + 2 ^ q = 2 ^ (m - 1 + q + 1) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hadd : (2 ^ m - 1) * 2 ^ q + 2 ^ q = 2 ^ m * 2 ^ q := by
      calc (2 ^ m - 1) * 2 ^ q + 2 ^ q = ((2 ^ m - 1) + 1) * 2 ^ q := by ring
        _ = 2 ^ m * 2 ^ q := by rw [Nat.sub_add_cancel hpos]
    rw [hadd, ← pow_add]
    congr 1; omega
  omega

/-- Case A evaluation of `sLevelExcessRadix 2` for `j < m`: constant across `0 ≤ j < m`. -/
private lemma sLevelExcessRadix_two_leading_ones_lt {q d_rem : ℕ} (hq : 1 ≤ q)
    (hdrem : d_rem < 2 ^ q) :
    ∀ (j m : ℕ), j < m →
      sLevelExcessRadix 2 ((2 ^ m - 1) * 2 ^ q + d_rem) j =
        (2 ^ (m - 1) - 1) * 2 ^ q + d_rem := by
  intro j
  induction j with
  | zero =>
    intro m hm
    rw [sLevelExcessRadix_zero]
    set d := (2 ^ m - 1) * 2 ^ q + d_rem
    have hd_pos : 1 ≤ d := by
      dsimp only [d]
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      have h2m1 : 1 ≤ 2 ^ m - 1 := by omega
      have h2q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
      nlinarith
    obtain ⟨hd_eq, _⟩ := excessRadixSum_two_eq hd_pos
    have hlog : Nat.log 2 d = m - 1 + q := log_two_leading_ones hm hdrem
    rw [hlog] at hd_eq
    have hsplit : 2 ^ m - 1 = 2 ^ (m - 1) + (2 ^ (m - 1) - 1) := by
      have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hpow : 2 ^ (m - 1 + q) = 2 ^ (m - 1) * 2 ^ q := pow_add 2 (m - 1) q
    have hd_rew : d = 2 ^ (m - 1) * 2 ^ q + ((2 ^ (m - 1) - 1) * 2 ^ q + d_rem) := by
      dsimp only [d]; rw [hsplit, add_mul]; ring
    omega
  | succ j ih =>
    intro m hjm
    set d := (2 ^ m - 1) * 2 ^ q + d_rem
    have hd2 : 2 ≤ d := by
      dsimp only [d]
      have h2q : 2 ≤ 2 ^ q := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h2m1 : 1 ≤ 2 ^ m - 1 := by omega
      nlinarith
    have hlog : Nat.log 2 d = m - 1 + q := log_two_leading_ones (by omega) hdrem
    rw [sLevelExcessRadix_two_eq hd2 j, hlog]
    have hsplit : 2 ^ m - 1 = 2 ^ (m - 1) + (2 ^ (m - 1) - 1) := by
      have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ']
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hsub : d - 2 ^ (m - 1 + q) = (2 ^ (m - 1) - 1) * 2 ^ q + d_rem := by
      have hpow : 2 ^ (m - 1 + q) = 2 ^ (m - 1) * 2 ^ q := pow_add 2 (m - 1) q
      dsimp only [d]
      rw [hpow, hsplit, add_mul]
      omega
    rw [hsub, ih (m - 1) (by omega)]
    have hm2 : 2 ≤ m := by omega
    have hexp : m - 1 + q - 1 = (m - 2) + q := by omega
    have hpow2 : 2 ^ (m - 1) - 1 = 2 ^ (m - 2) + (2 ^ (m - 2) - 1) := by
      have hp : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ 2 (by omega)
      omega
    rw [hexp, pow_add, show m - 1 - 1 = m - 2 by omega, hpow2, add_mul]
    ring

/-- Case B evaluation of `sLevelExcessRadix 2` for `m ≤ j`. -/
private lemma sLevelExcessRadix_two_leading_ones_ge {q d_rem : ℕ} (hq : 1 ≤ q)
    (hdrem : d_rem < 2 ^ q) :
    ∀ (m j : ℕ), 1 ≤ m → m ≤ j →
      sLevelExcessRadix 2 ((2 ^ m - 1) * 2 ^ q + d_rem) j =
        (2 ^ m - 1) * 2 ^ (q - 1) + sLevelExcessRadix 2 d_rem (j - m) := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro j _ hmj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    set d := (2 ^ (m + 1) - 1) * 2 ^ q + d_rem
    have hd2 : 2 ≤ d := by
      dsimp only [d]
      have h2q : 2 ≤ 2 ^ q := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
      have h2m : 1 ≤ 2 ^ (m + 1) - 1 := by
        have : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      nlinarith
    have hlog : Nat.log 2 d = m + q := by
      simpa using log_two_leading_ones (m := m + 1) (q := q) (by omega) hdrem
    rw [sLevelExcessRadix_two_eq hd2 j', hlog]
    have hsplit : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by
      rw [pow_succ']
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega
    have hsub : d - 2 ^ (m + q) = (2 ^ m - 1) * 2 ^ q + d_rem := by
      dsimp only [d]
      rw [pow_add 2 m q, hsplit, add_mul]
      omega
    rw [hsub]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [Nat.succ_sub_succ_eq_sub]
    · rw [ih j' hm_pos (by omega), Nat.succ_sub_succ_eq_sub]
      have hexp : m + q - 1 = m + (q - 1) := by omega
      rw [hexp, pow_add, hsplit, add_mul]
      ring

/-- Case A binomial valuation lower bound: `m ≤ padicValNat 2 (d.choose k)` for every `k`
in the window `[(2^(m-1) - 1) * 2^q + d_rem + 1, 2^(m-1) * 2^q - 1]`. -/
private lemma padicValNat_two_choose_window_ge {m q d_rem b : ℕ}
    (hm : 1 ≤ m) (hdb : d_rem < b) (hbq : b < 2 ^ q) :
    m ≤ padicValNat 2 (((2 ^ m - 1) * 2 ^ q + d_rem).choose ((2 ^ (m - 1) - 1) * 2 ^ q + b)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d := (2 ^ m - 1) * 2 ^ q + d_rem
  set k := (2 ^ (m - 1) - 1) * 2 ^ q + b
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have h2m1_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
  have hkd : k ≤ d := by
    have h1 : 2 ^ (m - 1) - 1 + 1 ≤ 2 ^ m - 1 := by omega
    have h2 : (2 ^ (m - 1) - 1) * 2 ^ q + 2 ^ q ≤ (2 ^ m - 1) * 2 ^ q := by
      calc (2 ^ (m - 1) - 1) * 2 ^ q + 2 ^ q = ((2 ^ (m - 1) - 1) + 1) * 2 ^ q := by ring
        _ ≤ (2 ^ m - 1) * 2 ^ q := Nat.mul_le_mul_right _ h1
    omega
  have hsub_eq : d - k = (2 ^ (m - 1) - 1) * 2 ^ q + (2 ^ q + d_rem - b) := by
    have hcoef : (2 ^ m - 1) * 2 ^ q =
        (2 ^ (m - 1) - 1) * 2 ^ q + (2 ^ (m - 1) - 1) * 2 ^ q + 2 ^ q := by
      have h1 : 2 ^ m - 1 = (2 ^ (m - 1) - 1) + (2 ^ (m - 1) - 1) + 1 := by omega
      rw [h1]; ring
    omega
  have hkum := padicValNat_choose_digitSum (p := 2) (n := d) (k := k) hkd
  simp only [Nat.reduceSub, one_mul] at hkum
  have hds_d : digitSum 2 d = m + digitSum 2 d_rem := by
    dsimp only [d]
    rw [digitSum_two_add_mul_pow q (2 ^ m - 1) d_rem (by omega), digitSum_two_pow_sub_one]
  have hds_k : digitSum 2 k = (m - 1) + digitSum 2 b := by
    dsimp only [k]
    rw [digitSum_two_add_mul_pow q (2 ^ (m - 1) - 1) b hbq, digitSum_two_pow_sub_one]
  have hds_dk : digitSum 2 (d - k) = (m - 1) + digitSum 2 (2 ^ q + d_rem - b) := by
    rw [hsub_eq, digitSum_two_add_mul_pow q (2 ^ (m - 1) - 1) (2 ^ q + d_rem - b) (by omega),
      digitSum_two_pow_sub_one]
  -- Show `2 + digitSum 2 d_rem ≤ digitSum 2 b + digitSum 2 (2 ^ q + d_rem - b)` via Lucas + Kummer
  have hbot : 2 + digitSum 2 d_rem ≤ digitSum 2 b + digitSum 2 (2 ^ q + d_rem - b) := by
    have hkum2 := padicValNat_choose_digitSum (p := 2) (n := 2 ^ q + d_rem) (k := b) (by omega)
    simp only [Nat.reduceSub, one_mul] at hkum2
    have hds_qd : digitSum 2 (2 ^ q + d_rem) = 1 + digitSum 2 d_rem := by
      have h1 : 2 ^ q + d_rem = 1 * 2 ^ q + d_rem := by ring
      rw [h1, digitSum_two_add_mul_pow q 1 d_rem (by omega)]
      simp [digitSum]
    have h2_dvd : 2 ∣ (2 ^ q + d_rem).choose b := by
      by_contra hnd
      have hdig := (not_dvd_choose_iff_digits_le (p := 2) (2 ^ q + d_rem) b).1 hnd
      -- Show `∀ i < q, b / 2 ^ i % 2 ≤ d_rem / 2 ^ i % 2`, contradicting `d_rem < b < 2 ^ q`
      have hle_b : b ≤ d_rem := by
        have hrepr : ∀ x < 2 ^ q, x = ∑ i ∈ Finset.range q, (x / 2 ^ i % 2) * 2 ^ i := by
          intro x hx
          have h1 := eq_sum_digits_pow (b := 2) x
          have hlen : (Nat.digits 2 x).length ≤ q := by
            rcases Nat.eq_zero_or_pos x with rfl | hxpos
            · simp
            · have h2 := Nat.base_pow_length_digits_le 2 x (by omega) (by omega)
              by_contra hgt
              push Not at hgt
              have h3 : 2 ^ (q + 1) ≤ 2 ^ (Nat.digits 2 x).length :=
                Nat.pow_le_pow_right (by omega) hgt
              rw [pow_succ'] at h3
              omega
          have hsplit : q = (Nat.digits 2 x).length + (q - (Nat.digits 2 x).length) := by omega
          conv_rhs => rw [hsplit, Finset.sum_range_add]
          have hzero : ∑ j ∈ Finset.range (q - (Nat.digits 2 x).length),
              (x / 2 ^ ((Nat.digits 2 x).length + j) % 2) * 2 ^ ((Nat.digits 2 x).length + j) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [div_pow_eq_zero_of_digits_length_le (by omega) x _ (by omega)]; simp
          rw [hzero, add_zero]
          conv_lhs => rw [h1]
          exact Finset.sum_congr rfl fun i _ => by rw [digits_getD_eq_div_mod (by omega)]
        rw [hrepr b hbq, hrepr d_rem (by omega)]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        apply Nat.mul_le_mul_right
        have hdi := hdig i
        have hpow_split : 2 ^ q = 2 ^ i * 2 ^ (q - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
        have hdiv_eq : (2 ^ q + d_rem) / 2 ^ i = 2 ^ (q - i) + d_rem / 2 ^ i := by
          rw [hpow_split, Nat.mul_add_div (Nat.pow_pos (by omega))]
        have hdvd2 : 2 ∣ 2 ^ (q - i) := dvd_pow_self 2 (by omega)
        obtain ⟨u, hu⟩ := hdvd2
        rw [hdiv_eq, hu, Nat.mul_add_mod] at hdi
        exact hdi
      omega
    have hv_pos : 1 ≤ padicValNat 2 ((2 ^ q + d_rem).choose b) := by
      rw [Nat.padicValNat_def]
      have hne : (2 ^ q + d_rem).choose b ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
      rcases (multiplicity_dvd_iff 1 _).1 (by simpa using h2_dvd) with h0 | hle
      · exact absurd h0 hne
      · exact hle
    omega
  rw [hds_d, hds_k, hds_dk] at hkum
  omega

/-- Case B exact binomial valuation shift:
`padicValNat 2 (d.choose ((2^m - 1) * S + b)) = m + padicValNat 2 (d_rem.choose b)`. -/
private lemma padicValNat_two_choose_shift_eq {m q d_rem b : ℕ}
    (hq : 1 ≤ q) (hb : b ≤ d_rem) (hdrem : d_rem < 2 ^ (q - 1)) :
    padicValNat 2 (((2 ^ m - 1) * 2 ^ q + d_rem).choose ((2 ^ m - 1) * 2 ^ (q - 1) + b)) =
      m + padicValNat 2 (d_rem.choose b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set S := 2 ^ (q - 1)
  have hQ : 2 ^ q = 2 * S := by
    dsimp only [S]
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
  set d := (2 ^ m - 1) * 2 ^ q + d_rem
  set k := (2 ^ m - 1) * S + b
  have hkd : k ≤ d := by
    dsimp only [k, d]; rw [hQ]; nlinarith
  have hsub_eq : d - k = (2 ^ m - 1) * S + (d_rem - b) := by
    dsimp only [d, k]; rw [hQ]
    have : (2 ^ m - 1) * (2 * S) = (2 ^ m - 1) * S + (2 ^ m - 1) * S := by ring
    omega
  have hkum1 := padicValNat_choose_digitSum (p := 2) (n := d) (k := k) hkd
  have hkum2 := padicValNat_choose_digitSum (p := 2) (n := d_rem) (k := b) hb
  simp only [Nat.reduceSub, one_mul] at hkum1 hkum2
  have hds_d : digitSum 2 d = m + digitSum 2 d_rem := by
    dsimp only [d]
    rw [digitSum_two_add_mul_pow q (2 ^ m - 1) d_rem (by omega), digitSum_two_pow_sub_one]
  have hds_k : digitSum 2 k = m + digitSum 2 b := by
    dsimp only [k, S]
    rw [digitSum_two_add_mul_pow (q - 1) (2 ^ m - 1) b (by omega), digitSum_two_pow_sub_one]
  have hds_dk : digitSum 2 (d - k) = m + digitSum 2 (d_rem - b) := by
    rw [hsub_eq]
    dsimp only [S]
    rw [digitSum_two_add_mul_pow (q - 1) (2 ^ m - 1) (d_rem - b) (by omega), digitSum_two_pow_sub_one]
  rw [hds_d, hds_k, hds_dk] at hkum1
  omega

/-- Frobenius power of `X ^ 2 + X` over `ZMod 2`:
`(X ^ 2 + X) ^ (2 ^ k) = X ^ (2 ^ (k + 1)) + X ^ (2 ^ k)`. -/
private lemma zmod2_X_sq_add_X_pow_two_pow (k : ℕ) :
    ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k)) =
      Polynomial.X ^ (2 ^ (k + 1)) + Polynomial.X ^ (2 ^ k) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
    have h2p : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := by
      rw [← map_natCast Polynomial.C, h2z, map_zero]
    simpa only [Nat.cast_ofNat] using h2p
  have hsq : ∀ A B : Polynomial (ZMod 2), (A + B) ^ 2 = A ^ 2 + B ^ 2 := by
    intro A B
    calc (A + B) ^ 2 = A ^ 2 + 2 * (A * B) + B ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [h2, zero_mul, add_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul, ih, hsq, ← pow_mul, ← pow_mul, ← pow_succ 2 (k + 1), ← pow_succ 2 k]

/-- Over `ZMod 2`, `(Y + 1) ^ (2 ^ m - 1) = ∑ i < 2 ^ m, Y ^ i`. -/
private lemma zmod2_add_one_pow_two_pow_sub_one (Y : Polynomial (ZMod 2)) (m : ℕ) :
    (Y + 1) ^ (2 ^ m - 1) = ∑ i ∈ Finset.range (2 ^ m), Y ^ i := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
    have h2p : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := by
      rw [← map_natCast Polynomial.C, h2z, map_zero]
    simpa only [Nat.cast_ofNat] using h2p
  have hsq : ∀ A B : Polynomial (ZMod 2), (A + B) ^ 2 = A ^ 2 + B ^ 2 := by
    intro A B
    calc (A + B) ^ 2 = A ^ 2 + 2 * (A * B) + B ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [h2, zero_mul, add_zero]
  have hfrob : ∀ k : ℕ, (Y + 1) ^ (2 ^ k) = Y ^ (2 ^ k) + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ 2 k, pow_mul, ih, hsq, ← pow_mul, ← pow_succ 2 k, one_pow]
  have hgeom : (Y + 1) * ∑ i ∈ Finset.range (2 ^ m), Y ^ i = Y ^ (2 ^ m) + 1 := by
    have hsub : ∀ A : Polynomial (ZMod 2), A - 1 = A + 1 := by
      intro A
      have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
        have : (-1 : ZMod 2) = 1 := rfl
        rw [← map_one Polynomial.C, ← map_neg, this]
      rw [sub_eq_add_neg, hneg1]
    have hg := geom_sum_mul Y (2 ^ m)
    rw [hsub Y, hsub (Y ^ (2 ^ m)), mul_comm] at hg
    exact hg
  have hpow_ne : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hmul_eq : (Y + 1) * (Y + 1) ^ (2 ^ m - 1) = (Y + 1) * ∑ i ∈ Finset.range (2 ^ m), Y ^ i := by
    rw [← pow_succ', Nat.sub_add_cancel hpow_ne, hfrob, hgeom]
  by_cases hY : Y + 1 = 0
  · have hY1 : Y = 1 := by
      have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
        have : (-1 : ZMod 2) = 1 := rfl
        rw [← map_one Polynomial.C, ← map_neg, this]
      rw [← hneg1]
      exact eq_neg_of_add_eq_zero_left hY
    rw [hY, hY1]
    cases m with
    | zero => simp
    | succ m =>
      have hne : 2 ^ (m + 1) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [zero_pow hne]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, h2, mul_zero]
  · exact mul_left_cancel₀ hY hmul_eq

/-- **Pure `𝔽_2[X]` Vanishing Lemma (ALL `d, j : ℕ`)**:
If `P ∈ 𝔽_2[X]` has degree `≤ d`, is divisible by `(X ^ 2 + X) ^ (sLevelExcessRadix 2 d j + 1)`,
and vanishes at every monomial `X ^ k` (`k < d`) where `j < padicValNat 2 (d.choose k)`,
then `P = 0`. -/
theorem pure_F2_vanishing_lemma (d j : ℕ) (P : Polynomial (ZMod 2))
    (hdeg : ∀ k > d, P.coeff k = 0)
    (hdiv : (Polynomial.X ^ 2 + Polynomial.X) ^ (sLevelExcessRadix 2 d j + 1) ∣ P)
    (hval : ∀ k < d, j < padicValNat 2 (d.choose k) → P.coeff k = 0) :
    P = 0 := by
  induction d using Nat.strong_induction_on generalizing j P with
  | ind d ih =>
    have hP_deg : P.natDegree ≤ d := by
      by_contra hgt
      push Not at hgt
      by_cases hP0 : P = 0
      · simp [hP0] at hgt
      · exact Polynomial.leadingCoeff_ne_zero.2 hP0 (hdeg P.natDegree hgt)
    -- Helper: degree of `(X^2 + X)^n` is `2 * n` and it is monic
    have hmonic_base : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)).Monic := by
      have hdeg1 : (Polynomial.X : Polynomial (ZMod 2)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 2)).degree := by
        simp
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
    have hdeg_base : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 2 := by
      have hlt : (Polynomial.X : Polynomial (ZMod 2)).natDegree < (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by
        simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hdeg_pow : ∀ n : ℕ, ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ^ n).natDegree = 2 * n := by
      intro n
      rw [hmonic_base.natDegree_pow, hdeg_base]
      ring
    -- If `d < 2 * (r + 1)`, then `P = 0` by degree comparison
    set r := sLevelExcessRadix 2 d j
    by_cases hdeg_kill : d < 2 * (r + 1)
    · by_contra hPne
      have hle : ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ^ (r + 1)).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_le_of_dvd hdiv hPne
      rw [hdeg_pow] at hle
      omega
    · push Not at hdeg_kill
      have hd2 : 2 ≤ d := by omega
      set L := Nat.log 2 d
      have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ d)
      have hlo : 2 ^ L ≤ d := Nat.pow_log_le_self 2 (by omega)
      have hhi : d < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) d
      rcases leading_ones_split_two L d hL1 hlo hhi with hall | ⟨m, q, d_rem, hm1, hq1, hmq, hdrem_lt, hd_eq⟩
      · -- `d + 1 = 2 ^ (L + 1)`: saturated for all `j`, so `r = d / 2` and `d < 2 * (r + 1)`!
        have hnz1 : ((Nat.digits 2 (d + 1)).filter (· ≠ 0)).length = 1 := by
          have hrew : d + 1 = 1 * 2 ^ (L + 1) + 0 := by omega
          rw [hrew, nz_add_mul_pow (by omega) (L + 1) 1 0 (Nat.pow_pos (by omega)),
            nz_of_pos_lt le_rfl (by omega)]
          simp
        have hsat : r = d / 2 := (sLevelExcessRadix_eq_div_iff (by omega) d j).2 (by omega)
        omega
      · set Q := 2 ^ q
        set S := 2 ^ (q - 1)
        have hQ_eq : Q = 2 * S := by
          dsimp only [Q, S]
          conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_succ']
        have hdrem_ltQ : d_rem < Q := by omega
        by_cases hjm : j < m
        · -- **Case A (`j < m`)**: direct lowest-term contradiction with no induction needed!
          have hr_eq : r = (2 ^ (m - 1) - 1) * Q + d_rem := by
            dsimp only [r]; rw [hd_eq]
            exact sLevelExcessRadix_two_leading_ones_lt hq1 hdrem_ltQ j m hjm
          rcases hdiv with ⟨A, hA⟩
          by_contra hPne
          have hAne : A ≠ 0 := fun h0 => hPne (by rw [hA, h0, mul_zero])
          have hA_deg : A.natDegree ≤ Q - d_rem - 2 := by
            have hmon : ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ^ (r + 1)).Monic :=
              hmonic_base.pow _
            have hdeg_mul : P.natDegree = 2 * (r + 1) + A.natDegree := by
              rw [hA, hmon.natDegree_mul' hAne, hdeg_pow]
            have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
            have h2m1_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
            have hd_minus : d - 2 * r = Q - d_rem := by
              rw [hd_eq, hr_eq]
              have h1 : 2 ^ m - 1 = 2 * (2 ^ (m - 1) - 1) + 1 := by omega
              rw [h1]; ring_nf; omega
            omega
          -- Pick lowest nonzero coefficient index `t` of `A`
          have hexA : ∃ t : ℕ, A.coeff t ≠ 0 := ⟨A.natDegree, Polynomial.leadingCoeff_ne_zero.2 hAne⟩
          let t := Nat.find hexA
          have ht_ne : A.coeff t ≠ 0 := Nat.find_spec hexA
          have ht_min : ∀ i < t, A.coeff i = 0 := fun i hi => by
            have hnot := Nat.find_min hexA hi
            push Not at hnot
            exact hnot
          have ht_le : t ≤ A.natDegree := Polynomial.le_natDegree_of_ne_zero ht_ne
          -- Compute `P.coeff (r + 1 + t) = A.coeff t ≠ 0`
          have hP_factor : P = Polynomial.X ^ (r + 1) * ((Polynomial.X + 1) ^ (r + 1) * A) := by
            rw [hA]
            have hx : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) =
                Polynomial.X * (Polynomial.X + 1) := by ring
            rw [hx, mul_pow, mul_assoc]
          have hP_coeff : P.coeff (r + 1 + t) = A.coeff t := by
            rw [hP_factor, add_comm (r + 1) t, Polynomial.coeff_X_pow_mul, Polynomial.coeff_mul]
            rw [Finset.sum_eq_single (0, t)]
            · have hB0 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (r + 1)).coeff 0 = 1 := by
                rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
                  Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow]
              rw [hB0, one_mul]
            · rintro ⟨u, v⟩ huv hne
              rw [Finset.mem_antidiagonal] at huv
              have hv_lt : v < t := by
                by_contra hge
                push Not at hge
                apply hne
                ext <;> dsimp <;> omega
              rw [ht_min v hv_lt, mul_zero]
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.2 (zero_add t)) hnot
          -- Yet `k = r + 1 + t` lies in the window where `padicValNat 2 (d.choose k) ≥ m > j`!
          set b := d_rem + 1 + t
          have hdb : d_rem < b := by omega
          have hbq : b < Q := by omega
          have hk_eq : r + 1 + t = (2 ^ (m - 1) - 1) * Q + b := by rw [hr_eq]; dsimp only [b]; omega
          have hk_lt_d : r + 1 + t < d := by
            rw [hk_eq, hd_eq]
            have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
            have h2m1_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
            have h1 : (2 ^ (m - 1) - 1) * Q + Q ≤ (2 ^ m - 1) * Q := by
              calc (2 ^ (m - 1) - 1) * Q + Q = 2 ^ (m - 1) * Q := by
                    calc (2 ^ (m - 1) - 1) * Q + Q = ((2 ^ (m - 1) - 1) + 1) * Q := by ring
                      _ = 2 ^ (m - 1) * Q := by rw [Nat.sub_add_cancel h2m1_pos]
                _ ≤ (2 ^ m - 1) * Q := Nat.mul_le_mul_right Q (by omega)
            omega
          have hval_ge : m ≤ padicValNat 2 (d.choose (r + 1 + t)) := by
            rw [hd_eq, hk_eq]
            exact padicValNat_two_choose_window_ge hm1 hdb hbq
          have hP0 := hval (r + 1 + t) hk_lt_d (by omega)
          rw [hP_coeff] at hP0
          exact ht_ne hP0
        · -- **Case B (`m ≤ j`)**: Frobenius factorization + strong induction on `d_rem < d`!
          push Not at hjm
          have hr_eq : r = (2 ^ m - 1) * S + sLevelExcessRadix 2 d_rem (j - m) := by
            dsimp only [r, S]; rw [hd_eq]
            exact sLevelExcessRadix_two_leading_ones_ge hq1 hdrem_ltQ m j hm1 hjm
          set r_rem := sLevelExcessRadix 2 d_rem (j - m)
          -- Factor `(X^2 + X)^(r + 1) = (X^Q + X^S)^(2^m - 1) * (X^2 + X)^(r_rem + 1)`
          have hfrob_fac : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ^ (r + 1) =
              (Polynomial.X ^ Q + Polynomial.X ^ S) ^ (2 ^ m - 1) *
                (Polynomial.X ^ 2 + Polynomial.X) ^ (r_rem + 1) := by
            have hr1 : r + 1 = (2 ^ m - 1) * S + (r_rem + 1) := by omega
            rw [hr1, pow_add, mul_comm (2 ^ m - 1) S, pow_mul]
            congr 2
            dsimp only [Q, S]
            have hq_succ : q = (q - 1) + 1 := (Nat.sub_add_cancel hq1).symm
            conv_rhs => rw [hq_succ]
            exact zmod2_X_sq_add_X_pow_two_pow (q - 1)
          rw [hfrob_fac] at hdiv
          rcases hdiv with ⟨A, hA⟩
          set R : Polynomial (ZMod 2) := (Polynomial.X ^ 2 + Polynomial.X) ^ (r_rem + 1) * A
          have hPR : P = (Polynomial.X ^ Q + Polynomial.X ^ S) ^ (2 ^ m - 1) * R := by
            rw [hA, mul_assoc]
          have hR_div : (Polynomial.X ^ 2 + Polynomial.X) ^ (r_rem + 1) ∣ R := ⟨A, rfl⟩
          -- Prove `R = 0` via IH on `d_rem < d`
          have hR0 : R = 0 := by
            by_cases hR_eq0 : R = 0
            · exact hR_eq0
            · have hF_monic : ((Polynomial.X ^ Q + Polynomial.X ^ S : Polynomial (ZMod 2)) ^ (2 ^ m - 1)).Monic := by
                apply Polynomial.Monic.pow
                have hlt : S < Q := by have : 0 < S := Nat.pow_pos (by omega); omega
                exact (Polynomial.monic_X_pow Q).add_of_left
                  (by simp only [Polynomial.degree_X_pow]; exact_mod_cast hlt)
              have hF_deg : ((Polynomial.X ^ Q + Polynomial.X ^ S : Polynomial (ZMod 2)) ^ (2 ^ m - 1)).natDegree =
                  (2 ^ m - 1) * Q := by
                have hlt : S < Q := by have : 0 < S := Nat.pow_pos (by omega); omega
                have h1 : (Polynomial.X ^ Q + Polynomial.X ^ S : Polynomial (ZMod 2)).natDegree = Q := by
                  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                    (by simp only [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]
                have hm1' : (Polynomial.X ^ Q + Polynomial.X ^ S : Polynomial (ZMod 2)).Monic :=
                  (Polynomial.monic_X_pow Q).add_of_left
                    (by simp only [Polynomial.degree_X_pow]; exact_mod_cast hlt)
                rw [hm1'.natDegree_pow, h1]
              have hR_deg : R.natDegree ≤ d_rem := by
                have hmul_deg : P.natDegree = (2 ^ m - 1) * Q + R.natDegree := by
                  rw [hPR, hF_monic.natDegree_mul' hR_eq0, hF_deg]
                omega
              -- Non-overlapping block extraction: `P.coeff ((2^m - 1) * S + b) = R.coeff b` for `b < S`
              have hF_expand : (Polynomial.X ^ Q + Polynomial.X ^ S : Polynomial (ZMod 2)) ^ (2 ^ m - 1) =
                  ∑ i ∈ Finset.range (2 ^ m), Polynomial.X ^ (((2 ^ m - 1) + i) * S) := by
                have hfac : (Polynomial.X ^ Q + Polynomial.X ^ S : Polynomial (ZMod 2)) =
                    Polynomial.X ^ S * (Polynomial.X ^ S + 1) := by
                  rw [mul_add, mul_one, ← pow_add, show S + S = Q by omega]
                rw [hfac, mul_pow, zmod2_add_one_pow_two_pow_sub_one, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← pow_mul, ← pow_mul, ← pow_add]
                congr 1; ring
              have hP_coeff_shift : ∀ b < S, P.coeff ((2 ^ m - 1) * S + b) = R.coeff b := by
                intro b hbS
                rw [hPR, hF_expand, Finset.sum_mul]
                change (Polynomial.lcoeff (ZMod 2) ((2 ^ m - 1) * S + b)) _ = _
                rw [map_sum]
                rw [Finset.sum_eq_single 0]
                · simp only [add_zero, Polynomial.lcoeff_apply]
                  rw [add_comm ((2 ^ m - 1) * S) b, Polynomial.coeff_X_pow_mul]
                · intro i _ hi0
                  simp only [Polynomial.lcoeff_apply]
                  have hlt : (2 ^ m - 1) * S + b < ((2 ^ m - 1) + i) * S := by
                    have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
                    have : ((2 ^ m - 1) + i) * S = (2 ^ m - 1) * S + i * S := by ring
                    have : S ≤ i * S := Nat.le_mul_of_pos_left S hi1
                    omega
                  rw [Polynomial.coeff_X_pow_mul']
                  simp [show ¬ ((2 ^ m - 1) + i) * S ≤ (2 ^ m - 1) * S + b by omega]
                · intro hnot
                  exact absurd (Finset.mem_range.2 (Nat.pow_pos (by omega))) hnot
              have hdrem_lt_d : d_rem < d := by
                rw [hd_eq]
                have h1 : 1 ≤ 2 ^ m - 1 := by
                  have : 2 ≤ 2 ^ m := by
                    calc 2 = 2 ^ 1 := (pow_one 2).symm
                      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
                  omega
                have h2 : 1 ≤ Q := Nat.one_le_pow q 2 (by omega)
                nlinarith
              refine ih d_rem hdrem_lt_d (j - m) R
                (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)) hR_div ?_
              intro b hb hvb
              rw [← hP_coeff_shift b (lt_trans hb hdrem_lt)]
              have hk_lt_d : (2 ^ m - 1) * S + b < d := by
                rw [hd_eq, hQ_eq]
                have h1 : 1 ≤ (2 ^ m - 1) * S := by
                  have h2m : 1 ≤ 2 ^ m - 1 := by
                    have : 2 ≤ 2 ^ m := by
                      calc 2 = 2 ^ 1 := (pow_one 2).symm
                        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
                    omega
                  exact Nat.mul_pos h2m (Nat.pow_pos (by omega))
                nlinarith
              have hval_eq : padicValNat 2 (d.choose ((2 ^ m - 1) * S + b)) =
                  m + padicValNat 2 (d_rem.choose b) := by
                rw [hd_eq]
                exact padicValNat_two_choose_shift_eq hq1 (le_of_lt hb) hdrem_lt
              exact hval ((2 ^ m - 1) * S + b) hk_lt_d (by omega)
          rw [hPR, hR0, mul_zero]

/-! ### Section 4C: Newton Peel-Off Upper Bound & Complete `p = 2` Staircase Theorems -/

/-- Exact falling-factorial expansion of any integer polynomial `G ∈ ℤ[X]` of degree `≤ d`. -/
private lemma int_poly_falling_expansion (d : ℕ) (G : Polynomial ℤ)
    (hdeg : ∀ k > d, G.coeff k = 0) :
    ∃ b : ℕ → ℤ,
      (∀ n : ℕ, (n.factorial : ℤ) * b n =
        ∑ t ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * G.eval (t : ℤ)) ∧
      G = ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (b n) * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ)) := by
  let Δ : ℕ → ℤ := fun n =>
    ∑ t ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * G.eval (t : ℤ)
  have hG_sum : G = ∑ k ∈ Finset.range (d + 1), Polynomial.C (G.coeff k) * Polynomial.X ^ k := by
    ext k
    change G.coeff k = (Polynomial.lcoeff ℤ k) _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hdeg k (by omega)
  have hΔ_dvd : ∀ n : ℕ, (n.factorial : ℤ) ∣ Δ n := by
    intro n
    have hΔ_eq : Δ n = ∑ k ∈ Finset.range (d + 1), G.coeff k * fwdDiffPow k n := by
      dsimp only [Δ]
      have hev : ∀ t : ℕ, G.eval (t : ℤ) = ∑ k ∈ Finset.range (d + 1), G.coeff k * (t : ℤ) ^ k := by
        intro t
        conv_lhs => rw [hG_sum]
        change Polynomial.evalRingHom (t : ℤ) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp
      have h1 : ∀ t ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * G.eval (t : ℤ) =
          ∑ k ∈ Finset.range (d + 1),
            G.coeff k * ((-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (t : ℤ) ^ k) := by
        intro t _
        rw [hev t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← Finset.mul_sum]; rfl
    rw [hΔ_eq]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (factorial_dvd_fwdDiffPow k n) _
  let b : ℕ → ℤ := fun n => Δ n / (n.factorial : ℤ)
  have hb_mul : ∀ n : ℕ, (n.factorial : ℤ) * b n = Δ n := fun n =>
    Int.mul_ediv_cancel' (hΔ_dvd n)
  refine ⟨b, hb_mul, ?_⟩
  -- Prove equality by mapping to `ℚ[X]` and comparing on `{0, 1, …, d}`
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  set R : Polynomial ℤ :=
    ∑ n ∈ Finset.range (d + 1),
      Polynomial.C (b n) * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ))
  set Q : Polynomial ℚ := G.map (Int.castRingHom ℚ) - R.map (Int.castRingHom ℚ)
  suffices hQ0 : Q = 0 from sub_eq_zero.1 hQ0
  have hdegG : (G.map (Int.castRingHom ℚ)).natDegree ≤ d := by
    by_contra hgt
    push Not at hgt
    by_cases h0 : G.map (Int.castRingHom ℚ) = 0
    · simp [h0] at hgt
    · have hne := Polynomial.leadingCoeff_ne_zero.2 h0
      rw [Polynomial.leadingCoeff, Polynomial.coeff_map, hdeg _ hgt, map_zero] at hne
      exact hne rfl
  have hdegR : (R.map (Int.castRingHom ℚ)).natDegree ≤ d := by
    dsimp only [R]
    rw [Polynomial.map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    have hprod_deg : (∏ i ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (i : ℤ)).map (Int.castRingHom ℚ)).natDegree ≤ n := by
      have h1 := Polynomial.natDegree_prod_le (Finset.range n)
        (fun i => (Polynomial.X - Polynomial.C (i : ℤ)).map (Int.castRingHom ℚ))
      have h2 : ∀ i ∈ Finset.range n,
          ((Polynomial.X - Polynomial.C (i : ℤ)).map (Int.castRingHom ℚ)).natDegree = 1 := by
        intro i _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.natDegree_X_sub_C]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
      exact h1
    have hmul_le := Polynomial.natDegree_mul_le (p := Polynomial.C ((Int.castRingHom ℚ) (b n)))
      (q := ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ)).map (Int.castRingHom ℚ))
    rw [Polynomial.natDegree_C, zero_add] at hmul_le
    exact le_trans hmul_le (le_trans hprod_deg (by omega))
  have hdegQ : Q.natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdegG hdegR)
  have hevalQ : ∀ m ∈ Finset.range (d + 1), Q.eval (m : ℚ) = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_map, Polynomial.eval_map]
    -- Show `R.eval (m : ℤ) = G.eval (m : ℤ)`
    have hRm : R.eval (m : ℤ) = G.eval (m : ℤ) := by
      dsimp only [R]
      change Polynomial.evalRingHom (m : ℤ) _ = _
      rw [map_sum]
      have hterm : ∀ n ∈ Finset.range (d + 1),
          Polynomial.evalRingHom (m : ℤ)
            (Polynomial.C (b n) * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ))) =
          if n ≤ m then (m.choose n : ℤ) * Δ n else 0 := by
        intro n _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        have hpeq : ∏ i ∈ Finset.range n, ((m : ℤ) - (i : ℤ)) = (m.choose n : ℤ) * (n.factorial : ℤ) := by
          rw [← zchoose_natCast, zchoose_mul_factorial]
        rw [hpeq]
        have hmul : b n * ((m.choose n : ℤ) * (n.factorial : ℤ)) = (m.choose n : ℤ) * Δ n := by
          rw [← hb_mul n]; ring
        rw [hmul]
        split_ifs with hnm
        · rfl
        · push Not at hnm
          rw [Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range (d + 1)).filter (fun n => n ≤ m) = Finset.range (m + 1) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      -- Expand `G` as a sum of monomials and apply `sum_choose_mul_fwdDiffPow`
      have hG_ev : ∀ t : ℕ, G.eval (t : ℤ) = ∑ k ∈ Finset.range (d + 1), G.coeff k * (t : ℤ) ^ k := by
        intro t
        conv_lhs => rw [hG_sum]
        change Polynomial.evalRingHom (t : ℤ) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp
      have hΔ_eq : ∀ n : ℕ, Δ n = ∑ k ∈ Finset.range (d + 1), G.coeff k * fwdDiffPow k n := by
        intro n
        dsimp only [Δ]
        have h1 : ∀ t ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * G.eval (t : ℤ) =
            ∑ k ∈ Finset.range (d + 1),
              G.coeff k * ((-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (t : ℤ) ^ k) := by
          intro t _; rw [hG_ev t, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]; rfl
      have h2 : ∀ n ∈ Finset.range (m + 1),
          (m.choose n : ℤ) * Δ n =
            ∑ k ∈ Finset.range (d + 1), G.coeff k * ((m.choose n : ℤ) * fwdDiffPow k n) := by
        intro n _
        rw [hΔ_eq n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl h2, Finset.sum_comm, hG_ev m]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← Finset.mul_sum, sum_choose_mul_fwdDiffPow]
    have hev1 : Polynomial.eval₂ (Int.castRingHom ℚ) (m : ℚ) G = ((G.eval (m : ℤ) : ℤ) : ℚ) := by
      simp
    have hev2 : Polynomial.eval₂ (Int.castRingHom ℚ) (m : ℚ) R = ((R.eval (m : ℤ) : ℤ) : ℚ) := by
      simp
    rw [hev1, hev2, hRm, sub_self]
  by_contra hQne
  have hroots : ∀ m ∈ Finset.range (d + 1), (m : ℚ) ∈ Q.roots := fun m hm =>
    (Polynomial.mem_roots hQne).2 (hevalQ m hm)
  have hcard_le : ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).card ≤ Q.roots.card := by
    have hsub : ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).val ≤ Q.roots := by
      rw [Multiset.le_iff_subset ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).nodup]
      intro x hx
      rcases Finset.mem_image.1 (Finset.mem_def.2 hx) with ⟨m, hm, rfl⟩
      exact hroots m hm
    exact Multiset.card_le_card hsub
  have himg_card : ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)).card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdeg_ge := Polynomial.card_roots' Q
  omega

private lemma prod_X_sub_nat_zmod_two (N : ℕ) :
    ∏ i ∈ Finset.range (2 * N), (Polynomial.X - Polynomial.C (i : ZMod 2)) =
      (Polynomial.X ^ 2 + Polynomial.X) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      pow_succ]
    have h0 : ((2 * N : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul]; change (0 : ZMod 2) * _ = 0; rw [zero_mul]
    have h1 : ((2 * N + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, h0, zero_add, Nat.cast_one]
    have hneg : (-1 : Polynomial (ZMod 2)) = 1 := by
      have : (-1 : ZMod 2) = 1 := rfl
      rw [← map_one Polynomial.C, ← map_neg, this]
    rw [h0, h1, map_zero, map_one, sub_zero, sub_eq_add_neg, hneg, mul_assoc]
    congr 1
    ring

/-- Modular divisibility helper for Newton peel-off:
if `G ∈ ℤ[X]` has degree `≤ d` and `2 ^ (v_2((2*r)!) + 1) ∣ G(x)` for all `x : ℤ`, then
`(X ^ 2 + X) ^ (r + 1) ∣ G mod 2` in `𝔽_2[X]`. -/
private lemma zmod2_dvd_of_eval_dvd_pow (d r : ℕ) (G : Polynomial ℤ)
    (hdeg : ∀ k > d, G.coeff k = 0)
    (heval : ∀ x : ℤ, (2 : ℤ) ^ (padicValNat 2 (2 * r).factorial + 1) ∣ G.eval x) :
    (Polynomial.X ^ 2 + Polynomial.X) ^ (r + 1) ∣ G.map (Int.castRingHom (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, hb_mul, hG_exp⟩ := int_poly_falling_expansion d G hdeg
  have hb_even : ∀ n < 2 * (r + 1), (2 : ℤ) ∣ b n := by
    intro n hn
    have hv_n_le : padicValNat 2 n.factorial + 1 ≤ padicValNat 2 (2 * r).factorial + 1 := by
      have hn_le : n ≤ 2 * r + 1 := by omega
      have hfac_dvd1 : n.factorial ∣ (2 * r + 1).factorial := Nat.factorial_dvd_factorial hn_le
      have hval1 : padicValNat 2 n.factorial ≤ padicValNat 2 (2 * r + 1).factorial := by
        simp only [Nat.padicValNat_def]
        have h1 : 2 ^ multiplicity 2 n.factorial ∣ (2 * r + 1).factorial :=
          dvd_trans ((multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)) hfac_dvd1
        rcases (multiplicity_dvd_iff _ _).1 h1 with h0 | hle
        · exact absurd h0 (Nat.factorial_ne_zero _)
        · exact hle
      have hval_odd : padicValNat 2 (2 * r + 1).factorial = padicValNat 2 (2 * r).factorial := by
        simp only [Nat.padicValNat_def]
        rw [Nat.factorial_succ, Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]
        have h0 : multiplicity 2 (2 * r + 1) = 0 := by
          apply Nat.eq_zero_of_le_zero
          by_contra hpos
          have h1 : 2 ^ 1 ∣ 2 * r + 1 :=
            (multiplicity_dvd_iff 1 (2 * r + 1)).2 (Or.inr (by omega))
          omega
        rw [h0, zero_add]
      omega
    have hΔ_dvd : (2 : ℤ) ^ (padicValNat 2 (2 * r).factorial + 1) ∣ (n.factorial : ℤ) * b n := by
      rw [hb_mul n]
      exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (heval (t : ℤ)) _
    have h2v1_dvd : (2 : ℤ) ^ (padicValNat 2 n.factorial + 1) ∣ (n.factorial : ℤ) * b n :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hv_n_le) hΔ_dvd
    set vn := padicValNat 2 n.factorial
    have hfac_split : 2 ^ vn ∣ n.factorial := by
      dsimp only [vn]; rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
    obtain ⟨u, hu⟩ := hfac_split
    have hnd_u : ¬ 2 ∣ u := by
      intro h2u
      have hdvd1 : 2 ^ (vn + 1) ∣ n.factorial := by
        rw [hu, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ vn) h2u
      rcases (multiplicity_dvd_iff (vn + 1) n.factorial).1 hdvd1 with h0 | hle
      · exact Nat.factorial_ne_zero n h0
      · have : vn = multiplicity 2 n.factorial := Nat.padicValNat_def
        omega
    have huZ : (n.factorial : ℤ) = (2 : ℤ) ^ vn * (u : ℤ) := by exact_mod_cast hu
    rw [huZ, mul_assoc, pow_succ] at h2v1_dvd
    have h2_ub : (2 : ℤ) ∣ (u : ℤ) * b n :=
      (mul_dvd_mul_iff_left (pow_ne_zero vn (by norm_num : (2 : ℤ) ≠ 0))).1 h2v1_dvd
    have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.1 Nat.prime_two
    rcases hp2.dvd_or_dvd h2_ub with h2u | h2b
    · exact absurd (by exact_mod_cast h2u) hnd_u
    · exact h2b
  have hP_exp : G.map (Int.castRingHom (ZMod 2)) = ∑ n ∈ Finset.range (d + 1),
      Polynomial.C ((b n : ZMod 2)) *
        ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ZMod 2)) := by
    conv_lhs => rw [hG_exp]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hP_exp]
  refine Finset.dvd_sum fun n _ => ?_
  by_cases hlt : n < 2 * (r + 1)
  · have hb0 : (b n : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (b n) 2).2 (hb_even n hlt)
    rw [hb0, map_zero, zero_mul]
    exact dvd_zero _
  · push Not at hlt
    rw [← prod_X_sub_nat_zmod_two (r + 1)]
    have hsub_dvd : (∏ i ∈ Finset.range (2 * (r + 1)), (Polynomial.X - Polynomial.C (i : ZMod 2))) ∣
        ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ZMod 2)) := by
      have hsplit : n = 2 * (r + 1) + (n - 2 * (r + 1)) := by omega
      conv_rhs => rw [hsplit, Finset.prod_range_add]
      exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right hsub_dvd _

/-- **Newton Peel-Off Upper Bound (`p = 2`, ALL `d, s : ℕ`)**:
No level-`s` binomially weighted degree-`d` polynomial can vanish identically modulo
`2 ^ (sLevelPrecisionExp 2 d s + 1)` on `ℤ`. -/
theorem not_hasSLevelFixedDivisor_two_succ (d s : ℕ) :
    ¬ HasSLevelFixedDivisor 2 d s (sLevelPrecisionExp 2 d s + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨c, hnd, _, hdiv⟩
  set M := sLevelPrecisionExp 2 d s
  set F : Polynomial ℤ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℤ) * c k) * Polynomial.X ^ k
  have hF_coeff : ∀ k : ℕ, F.coeff k = if k ≤ d then (d.choose k : ℤ) * c k else 0 := by
    intro k
    dsimp only [F]
    change (Polynomial.lcoeff ℤ k) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  have hF_eval : ∀ x : ℤ, F.eval x = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k := by
    intro x
    dsimp only [F]
    change Polynomial.evalRingHom x _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  -- Induct on `j ≤ s + 1` showing `F = C (2 ^ j) * G` for some `G ∈ ℤ[X]` of degree `≤ d`
  have hpeel : ∀ j ≤ s + 1, ∃ G : Polynomial ℤ, (∀ k > d, G.coeff k = 0) ∧
      F = Polynomial.C ((2 : ℤ) ^ j) * G := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨F, fun k hk => ?_, by simp⟩
      have hnot : ¬ k ≤ d := by omega
      rw [hF_coeff, ite_eq_right_iff.2 (fun h => absurd h hnot)]
    | succ j ih =>
      intro hjs1
      obtain ⟨G, hG_deg, hFG⟩ := ih (by omega)
      set P : Polynomial (ZMod 2) := G.map (Int.castRingHom (ZMod 2))
      have hP_deg : ∀ k > d, P.coeff k = 0 := fun k hk => by
        rw [Polynomial.coeff_map, hG_deg k hk, map_zero]
      have hP_val : ∀ k < d, j < padicValNat 2 (d.choose k) → P.coeff k = 0 := by
        intro k hk hvk
        have h2j1_ch : (2 : ℤ) ^ (j + 1) ∣ (d.choose k : ℤ) := by
          have hnat : 2 ^ (j + 1) ∣ d.choose k := by
            have hle : j + 1 ≤ multiplicity 2 (d.choose k) := by
              rw [← Nat.padicValNat_def]; omega
            exact (multiplicity_dvd_iff _ _).2 (Or.inr hle)
          exact_mod_cast hnat
        have hF_ck : (2 : ℤ) ^ j * G.coeff k = (d.choose k : ℤ) * c k := by
          have h1 := congr_arg (fun Q : Polynomial ℤ => Q.coeff k) hFG
          rw [Polynomial.coeff_C_mul, hF_coeff, ite_eq_left_iff.2 (fun h => absurd (le_of_lt hk) h)] at h1
          exact h1.symm
        have h2j1_mul : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ j * G.coeff k := by
          rw [hF_ck]
          exact dvd_mul_of_dvd_left h2j1_ch (c k)
        rw [pow_succ] at h2j1_mul
        have h2_G : (2 : ℤ) ∣ G.coeff k :=
          (mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2 : ℤ) ≠ 0))).1 h2j1_mul
        rw [Polynomial.coeff_map]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (G.coeff k) 2).2 h2_G
      have hP_div : (Polynomial.X ^ 2 + Polynomial.X) ^ (sLevelExcessRadix 2 d j + 1) ∣ P := by
        refine zmod2_dvd_of_eval_dvd_pow d (sLevelExcessRadix 2 d j) G hG_deg fun x => ?_
        have hFx : (2 : ℤ) ^ (M + 1) ∣ (2 : ℤ) ^ j * G.eval x := by
          have := hdiv x
          rw [← hF_eval x, hFG, Polynomial.eval_mul, Polynomial.eval_C] at this
          exact this
        have hj_le_M : j ≤ M + 1 := by
          dsimp only [M, sLevelPrecisionExp]; omega
        have hpow : (2 : ℤ) ^ (M + 1) = (2 : ℤ) ^ j * (2 : ℤ) ^ (M + 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le_M]
        rw [hpow] at hFx
        have hGx : (2 : ℤ) ^ (M + 1 - j) ∣ G.eval x :=
          (mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2 : ℤ) ≠ 0))).1 hFx
        have hr_le : sLevelExcessRadix 2 d j ≤ sLevelExcessRadix 2 d s :=
          sLevelExcessRadix_two_mono (by omega)
        have hval_le : padicValNat 2 (2 * sLevelExcessRadix 2 d j).factorial ≤
            padicValNat 2 (2 * sLevelExcessRadix 2 d s).factorial := by
          simp only [Nat.padicValNat_def]
          have hfd : (2 * sLevelExcessRadix 2 d j).factorial ∣ (2 * sLevelExcessRadix 2 d s).factorial :=
            Nat.factorial_dvd_factorial (by omega)
          have h1 : 2 ^ multiplicity 2 (2 * sLevelExcessRadix 2 d j).factorial ∣
              (2 * sLevelExcessRadix 2 d s).factorial :=
            dvd_trans ((multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)) hfd
          rcases (multiplicity_dvd_iff _ _).1 h1 with h0 | hle
          · exact absurd h0 (Nat.factorial_ne_zero _)
          · exact hle
        have hexp_le : padicValNat 2 (2 * sLevelExcessRadix 2 d j).factorial + 1 ≤ M + 1 - j := by
          have hM_def : M = s + padicValNat 2 (2 * sLevelExcessRadix 2 d s).factorial := rfl
          omega
        exact dvd_trans (pow_dvd_pow (2 : ℤ) hexp_le) hGx
      have hP0 : P = 0 := pure_F2_vanishing_lemma d j P hP_deg hP_div hP_val
      have h2_dvd_G : ∀ k : ℕ, (2 : ℤ) ∣ G.coeff k := fun k => by
        have hck := congr_arg (fun Q : Polynomial (ZMod 2) => Q.coeff k) hP0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hck
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (G.coeff k) 2).1 hck
      let G' : Polynomial ℤ :=
        ∑ k ∈ Finset.range (d + 1), Polynomial.C (G.coeff k / 2) * Polynomial.X ^ k
      have hG'_coeff : ∀ k : ℕ, G'.coeff k = if k ≤ d then G.coeff k / 2 else 0 := by
        intro k
        dsimp only [G']
        change (Polynomial.lcoeff ℤ k) _ = _
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨G', fun k hk => by
        have hnot : ¬ k ≤ d := by omega
        rw [hG'_coeff, ite_eq_right_iff.2 (fun h => absurd h hnot)], ?_⟩
      rw [hFG, pow_succ, map_mul, mul_assoc]
      congr 1
      ext k
      rw [Polynomial.coeff_C_mul, hG'_coeff]
      split_ifs with hk
      · exact (Int.mul_ediv_cancel' (h2_dvd_G k)).symm
      · rw [hG_deg k (by omega), mul_zero]
  obtain ⟨G, _, hFG⟩ := hpeel (s + 1) le_rfl
  have hcd := congr_arg (fun Q : Polynomial ℤ => Q.coeff d) hFG
  rw [hF_coeff, ite_eq_left_iff.2 (fun h => absurd le_rfl h), Nat.choose_self, Nat.cast_one,
    one_mul, Polynomial.coeff_C_mul] at hcd
  exact hnd ⟨G.coeff d, hcd⟩

/-- **Headline Theorem 1 (Exact `p = 2` `s`-Level Fixed-Divisor Theorem, ALL `d, s : ℕ`)**:
For every degree `d : ℕ` and every level `s : ℕ`, the exact maximal `2`-adic fixed-divisor
exponent at level `s` is `sLevelPrecisionExp 2 d s = s + v_2((2 * sLevelExcessRadix 2 d s)!)`. -/
theorem binomPoly_sLevel_fixedDivisor_two_exact (d s : ℕ) :
    HasSLevelFixedDivisor 2 d s (sLevelPrecisionExp 2 d s) ∧
      ¬ HasSLevelFixedDivisor 2 d s (sLevelPrecisionExp 2 d s + 1) :=
  ⟨hasSLevelFixedDivisor_two_lower d s, not_hasSLevelFixedDivisor_two_succ d s⟩

/-- **Headline Theorem 2 (Complete `p = 2` Higher-Precision Valuation Staircase, ALL `d, m, v` with `v < m`)**:
A degree-`d` shift-annihilator with target `2 ^ v` over `ZMod (2 ^ m)` exists if and only if
`v_2((2 * sLevelExcessRadix 2 d (m - 1 - v))!) ≤ v`. -/
theorem exists_shiftAnnihilator_pow_zmod_two_pow_iff {d m v : ℕ} (hv : v < m) :
    (∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
      IsShiftAnnihilator d ((2 : ZMod (2 ^ m)) ^ v) A w) ↔
      padicValNat 2 (Nat.factorial (2 * sLevelExcessRadix 2 d (m - 1 - v))) ≤ v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdual := exists_shiftAnnihilator_pow_zmod_pow_iff_not_sLevel (p := 2) (d := d) hv
  simp only [Nat.cast_ofNat] at hdual
  rw [hdual]
  set s := m - 1 - v
  have hmsv : m = s + v + 1 := by omega
  constructor
  · intro hnot
    by_contra hgt
    push Not at hgt
    have hm_le : m ≤ sLevelPrecisionExp 2 d s := by
      unfold sLevelPrecisionExp; omega
    exact hnot (hasSLevelFixedDivisor_mono_M hm_le (hasSLevelFixedDivisor_two_lower d s))
  · intro hle hhas
    have hge : sLevelPrecisionExp 2 d s + 1 ≤ m := by
      unfold sLevelPrecisionExp; omega
    exact not_hasSLevelFixedDivisor_two_succ d s (hasSLevelFixedDivisor_mono_M hge hhas)

/-! ### Section 4D: Concrete Certified Phase Transition for `(p = 2, d = 6)` -/

private lemma sLevelExcessRadix_2_6 (s : ℕ) :
    sLevelExcessRadix 2 6 s = if s ≤ 1 then 2 else 3 := by
  rcases s with _ | s
  · decide
  · rcases s with _ | s
    · decide
    · have hge2 : ((Nat.digits 2 (6 + 1)).filter (· ≠ 0)).length - 1 ≤ s + 2 := by
        have hlen : ((Nat.digits 2 (6 + 1)).filter (· ≠ 0)).length = 3 := by decide
        omega
      have hsat := (sLevelExcessRadix_eq_div_iff (p := 2) (by omega) 6 (s + 2)).2 hge2
      simpa using hsat

private lemma padicValNat_2_fact_4 : padicValNat 2 (Nat.factorial 4) = 3 := by
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := 4) Nat.prime_two
  rw [Nat.padicValNat_def]
  have h4 : 4 - (Nat.digits 2 4).sum = 3 := by decide
  simpa [h4] using hleg

private lemma padicValNat_2_fact_6 : padicValNat 2 (Nat.factorial 6) = 4 := by
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := 6) Nat.prime_two
  rw [Nat.padicValNat_def]
  have h6 : 6 - (Nat.digits 2 6).sum = 4 := by decide
  simpa [h6] using hleg

/-- **Headline Theorem 3 (Certified Phase-Transition Staircase for `(p = 2, d = 6)`)**:
Resolves the `(p = 2, d = 6)` higher-precision anomaly across all precisions `m ≥ 1`:
- `m ∈ {1, 2, 3}`: no nonzero target is achievable;
- `m ∈ {4, 5}`: minimal achievable valuation is `v = 3` (`2 ^ 3` achievable, `v < 3` impossible);
- `m ≥ 6`: minimal achievable valuation jumps to `v = 4` (`2 ^ 4` achievable, `v < 4` impossible). -/
theorem staircase_2_6_exact :
    (∀ m ∈ ({1, 2, 3} : Finset ℕ), ∀ v < m,
      ¬ ∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 6 ((2 : ZMod (2 ^ m)) ^ v) A w) ∧
    (∀ m ∈ ({4, 5} : Finset ℕ),
      (∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 6 ((2 : ZMod (2 ^ m)) ^ 3) A w) ∧
      (∀ v < 3, ¬ ∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 6 ((2 : ZMod (2 ^ m)) ^ v) A w)) ∧
    (∀ m ≥ 6,
      (∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 6 ((2 : ZMod (2 ^ m)) ^ 4) A w) ∧
      (∀ v < 4, ¬ ∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 6 ((2 : ZMod (2 ^ m)) ^ v) A w)) := by
  have hval_6 : ∀ s : ℕ,
      padicValNat 2 (Nat.factorial (2 * sLevelExcessRadix 2 6 s)) = if s ≤ 1 then 3 else 4 := by
    intro s
    rw [sLevelExcessRadix_2_6 s]
    split_ifs
    · exact padicValNat_2_fact_4
    · exact padicValNat_2_fact_6
  refine ⟨?_, ?_, ?_⟩
  · intro m hm v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff hv, hval_6]
    split_ifs <;> omega
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine ⟨?_, fun v hv => ?_⟩
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : 3 < m), hval_6]
      have hle : m - 1 - 3 ≤ 1 := by omega
      simp [hle]
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : v < m), hval_6]
      split_ifs <;> omega
  · intro m hm
    refine ⟨?_, fun v hv => ?_⟩
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : 4 < m), hval_6]
      split_ifs <;> omega
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : v < m), hval_6]
      have hgt : ¬ m - 1 - v ≤ 1 := by omega
      simp [hgt]
      omega

private lemma sLevelExcessRadix_2_12 (s : ℕ) :
    sLevelExcessRadix 2 12 s = if s ≤ 1 then 4 else 6 := by
  rcases s with _ | s
  · decide
  · rcases s with _ | s
    · decide
    · have hge2 : ((Nat.digits 2 (12 + 1)).filter (· ≠ 0)).length - 1 ≤ s + 2 := by
        have hlen : ((Nat.digits 2 (12 + 1)).filter (· ≠ 0)).length = 3 := by decide
        omega
      have hsat := (sLevelExcessRadix_eq_div_iff (p := 2) (by omega) 12 (s + 2)).2 hge2
      simpa using hsat

private lemma padicValNat_2_fact_8 : padicValNat 2 (Nat.factorial 8) = 7 := by
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := 8) Nat.prime_two
  rw [Nat.padicValNat_def]
  have h8 : 8 - (Nat.digits 2 8).sum = 7 := by decide
  simpa [h8] using hleg

private lemma padicValNat_2_fact_12 : padicValNat 2 (Nat.factorial 12) = 10 := by
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := 12) Nat.prime_two
  rw [Nat.padicValNat_def]
  have h12 : 12 - (Nat.digits 2 12).sum = 10 := by decide
  simpa [h12] using hleg

/-- **Headline Theorem 3B (Certified Multi-Step Valuation Ramp for `(p = 2, d = 12)`)**:
Showcases a genuine multi-step valuation ramp (`r_2(12, 0) = r_2(12, 1) = 4`, `r_2(12, s) = 6`
for `s ≥ 2`; `F_{2,12} = [7, 8, 12, 13, ...]`) across all precisions `m ≥ 1`:
- `1 ≤ m ≤ 7`: no nonzero target is achievable;
- `m ∈ {8, 9}`: minimal achievable valuation is `v = 7`;
- `m = 10`: minimal achievable valuation ramps to `v = 8`;
- `m = 11`: minimal achievable valuation ramps to `v = 9`;
- `m ≥ 12`: minimal achievable valuation stabilizes at `v = 10 = v_2(12!)`. -/
theorem staircase_2_12_exact :
    (∀ m, 1 ≤ m → m ≤ 7 → ∀ v < m,
      ¬ ∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 12 ((2 : ZMod (2 ^ m)) ^ v) A w) ∧
    (∀ m ∈ ({8, 9} : Finset ℕ),
      (∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 12 ((2 : ZMod (2 ^ m)) ^ 7) A w) ∧
      (∀ v < 7, ¬ ∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 12 ((2 : ZMod (2 ^ m)) ^ v) A w)) ∧
    ((∃ (A : Finset (ZMod (2 ^ 10))) (w : ZMod (2 ^ 10) → ZMod (2 ^ 10)),
        IsShiftAnnihilator 12 ((2 : ZMod (2 ^ 10)) ^ 8) A w) ∧
     (∀ v < 8, ¬ ∃ (A : Finset (ZMod (2 ^ 10))) (w : ZMod (2 ^ 10) → ZMod (2 ^ 10)),
        IsShiftAnnihilator 12 ((2 : ZMod (2 ^ 10)) ^ v) A w)) ∧
    ((∃ (A : Finset (ZMod (2 ^ 11))) (w : ZMod (2 ^ 11) → ZMod (2 ^ 11)),
        IsShiftAnnihilator 12 ((2 : ZMod (2 ^ 11)) ^ 9) A w) ∧
     (∀ v < 9, ¬ ∃ (A : Finset (ZMod (2 ^ 11))) (w : ZMod (2 ^ 11) → ZMod (2 ^ 11)),
        IsShiftAnnihilator 12 ((2 : ZMod (2 ^ 11)) ^ v) A w)) ∧
    (∀ m ≥ 12,
      (∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 12 ((2 : ZMod (2 ^ m)) ^ 10) A w) ∧
      (∀ v < 10, ¬ ∃ (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
          IsShiftAnnihilator 12 ((2 : ZMod (2 ^ m)) ^ v) A w)) := by
  have hval_12 : ∀ s : ℕ,
      padicValNat 2 (Nat.factorial (2 * sLevelExcessRadix 2 12 s)) = if s ≤ 1 then 7 else 10 := by
    intro s
    rw [sLevelExcessRadix_2_12 s]
    split_ifs
    · exact padicValNat_2_fact_8
    · exact padicValNat_2_fact_12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m _ hm7 v hv
    rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff hv, hval_12]
    split_ifs <;> omega
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine ⟨?_, fun v hv => ?_⟩
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : 7 < m), hval_12]
      split_ifs <;> omega
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : v < m), hval_12]
      split_ifs <;> omega
  · refine ⟨?_, fun v hv => ?_⟩
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : 8 < 10), hval_12]
      split_ifs <;> omega
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : v < 10), hval_12]
      split_ifs <;> omega
  · refine ⟨?_, fun v hv => ?_⟩
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : 9 < 11), hval_12]
      split_ifs <;> omega
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : v < 11), hval_12]
      split_ifs <;> omega
  · intro m hm
    refine ⟨?_, fun v hv => ?_⟩
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : 10 < m), hval_12]
      split_ifs <;> omega
    · rw [exists_shiftAnnihilator_pow_zmod_two_pow_iff (by omega : v < m), hval_12]
      have hgt : ¬ m - 1 - v ≤ 1 := by omega
      simp [hgt]
      omega

/-! ## Section 5 (Part 5): General / Odd-`p` Exactness (`d < p ^ 2`), Clamped-Step Lower Bounds & `L = 2, t = 0` Cancellation -/

/-- Carry-free binomial helper for `a * p ^ L + d'` with `a < p` and `d' < p ^ L`. -/
private lemma not_dvd_choose_mul_pow_add {p L a d' : ℕ} [hp : Fact p.Prime]
    (hap : a < p) (hd' : d' < p ^ L) :
    ¬ p ∣ (a * p ^ L + d').choose (a * p ^ L) := by
  rw [not_dvd_choose_iff_digits_le]
  intro i
  by_cases hi : i < L
  · have hpow_split : p ^ L = p ^ i * p ^ (L - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hdiv : (a * p ^ L) / p ^ i = a * p ^ (L - i) := by
      rw [hpow_split, show a * (p ^ i * p ^ (L - i)) = p ^ i * (a * p ^ (L - i)) by ring,
        Nat.mul_div_cancel_left _ (Nat.pow_pos hp.out.pos)]
    have hp_dvd : p ∣ a * p ^ (L - i) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
    rw [hdiv, Nat.dvd_iff_mod_eq_zero.1 hp_dvd]
    exact Nat.zero_le _
  · by_cases hiL : i = L
    · rw [hiL]
      have h1 : (a * p ^ L) / p ^ L % p = a := by
        rw [Nat.mul_div_cancel _ (Nat.pow_pos hp.out.pos), Nat.mod_eq_of_lt hap]
      have h2 : (a * p ^ L + d') / p ^ L % p = a := by
        rw [mul_comm a, Nat.mul_add_div (Nat.pow_pos hp.out.pos), Nat.div_eq_of_lt hd',
          add_zero, Nat.mod_eq_of_lt hap]
      rw [h1, h2]
    · have hge : L + 1 ≤ i := by omega
      have hlt : a * p ^ L < p ^ i := by
        have h1 : a * p ^ L < p ^ (L + 1) := by
          rw [pow_succ']
          have := Nat.mul_lt_mul_of_pos_right hap (Nat.pow_pos hp.out.pos (n := L))
          linarith
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.out.pos hge)
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      exact Nat.zero_le _

/-- **Part 5A (General Clamped-Step Lower Bound — ALL primes `p`, `L ≥ 1`, `1 ≤ a < p`, `d' < p ^ L`)**:
Multiplying any level-`s` witness `F'` on `d'` (shifted by `a * p ^ L`) by `p * (X)_{a * p ^ L}`
produces a level-`(s + 1)` witness on `a * p ^ L + d'` with fixed-divisor exponent
`1 + v_p((a * p ^ L)!) + M'`. -/
theorem odd_sLevel_lower_of_clamped_step {p L a d' s M' : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hap : a < p) (hd' : d' < p ^ L)
    (h : HasSLevelFixedDivisor p d' s M') :
    HasSLevelFixedDivisor p (a * p ^ L + d') (s + 1)
      (1 + padicValNat p (Nat.factorial (a * p ^ L)) + M') := by
  rcases h with ⟨c', hnd', hd's, hdiv'⟩
  set N := a * p ^ L
  set d := N + d'
  set V := padicValNat p N.factorial
  set M := 1 + V + M'
  let F'_poly : Polynomial ℚ :=
    ∑ k ∈ Finset.range (d' + 1), Polynomial.C ((d'.choose k : ℚ) * (c' k : ℚ)) * Polynomial.X ^ k
  have hF'_norm : IsBinomNormalizedScaled p d' (c' d' : pLocalSubring p) F'_poly :=
    ⟨fun k => (c' k : pLocalSubring p), rfl, rfl⟩
  let F'_shift : Polynomial ℚ :=
    F'_poly.comp (Polynomial.X + Polynomial.C ((-(N : pLocalSubring p) : pLocalSubring p) : ℚ))
  have hF'_shift_norm : IsBinomNormalizedScaled p d' (c' d' : pLocalSubring p) F'_shift :=
    hF'_norm.comp_add_C (-(N : pLocalSubring p))
  have hFtop_norm : IsBinomNormalizedScaled p N (p : pLocalSubring p)
      (Polynomial.C (p : ℚ) * ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℚ))) :=
    isBinomNormalized_p_mul_fallingFactorial hL ha1 hap
  have hcf : ¬ p ∣ (N + d').choose N := not_dvd_choose_mul_pow_add hap hd'
  have hprod_norm : IsBinomNormalizedScaled p d
      ((p : pLocalSubring p) * (c' d' : pLocalSubring p))
      ((Polynomial.C (p : ℚ) * ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℚ))) * F'_shift) :=
    hFtop_norm.mul_of_not_dvd_choose hF'_shift_norm hcf
  rcases hprod_norm with ⟨cLoc, hcLoc_d, hcLoc_eq⟩
  let Floc : Polynomial (pLocalSubring p) :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (((d.choose k : ℕ) : pLocalSubring p) * cLoc k) * Polynomial.X ^ k
  -- Evaluate `Floc` at any integer `x : ℤ` via its factorization in `ℚ`
  have hFloc_eval_eq : ∀ x : ℤ,
      Floc.eval (x : pLocalSubring p) =
        (((p : ℤ) * (∏ i ∈ Finset.range N, (x - (i : ℤ))) *
          ∑ k ∈ Finset.range (d' + 1), (d'.choose k : ℤ) * c' k * (x - (N : ℤ)) ^ k : ℤ) :
          pLocalSubring p) := by
    intro x
    apply Subtype.ext
    have hsub_ev : ((Floc.eval (x : pLocalSubring p) : pLocalSubring p) : ℚ) =
        (∑ k ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose k : ℚ) * (cLoc k : ℚ)) * Polynomial.X ^ k).eval (x : ℚ) := by
      dsimp only [Floc]
      change (pLocalSubring p).subtype (Polynomial.evalRingHom (x : pLocalSubring p) _) =
        Polynomial.evalRingHom (x : ℚ) _
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
          Polynomial.eval_X, map_mul, map_pow, map_natCast, map_intCast]
        rfl
    rw [hsub_ev, ← hcLoc_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hprod_ev : ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℚ)).eval (x : ℚ) =
        ((∏ i ∈ Finset.range N, (x - (i : ℤ)) : ℤ) : ℚ) := by
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    have hF'_ev : F'_shift.eval (x : ℚ) =
        ((∑ k ∈ Finset.range (d' + 1), (d'.choose k : ℤ) * c' k * (x - (N : ℤ)) ^ k : ℤ) : ℚ) := by
      dsimp only [F'_shift, F'_poly]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hxN : (x : ℚ) + ((-(N : pLocalSubring p) : pLocalSubring p) : ℚ) = ((x - (N : ℤ) : ℤ) : ℚ) := by
        change (x : ℚ) + -(N : ℚ) = ((x - (N : ℤ) : ℤ) : ℚ)
        push_cast; ring
      rw [hxN]
      change Polynomial.evalRingHom _ _ = _
      rw [map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    rw [hprod_ev, hF'_ev]
    push_cast
    rfl
  have hFloc_dvd : ∀ x : ℤ, ((p : pLocalSubring p) ^ M) ∣ Floc.eval (x : pLocalSubring p) := by
    intro x
    rw [hFloc_eval_eq x]
    have h1 : (p : ℤ) ^ (1 + V) ∣ (p : ℤ) * ∏ i ∈ Finset.range N, (x - (i : ℤ)) := by
      have hfac_dvd : (N.factorial : ℤ) ∣ ∏ i ∈ Finset.range N, (x - (i : ℤ)) :=
        factorial_dvd_prod_int_sub N x
      have hpV_dvd : (p : ℤ) ^ V ∣ (N.factorial : ℤ) := by
        have hnat : p ^ V ∣ N.factorial := by
          dsimp only [V]; rw [Nat.padicValNat_def]
          exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
        exact_mod_cast hnat
      rw [pow_add, pow_one]
      exact mul_dvd_mul_left (p : ℤ) (dvd_trans hpV_dvd hfac_dvd)
    have h2 : (p : ℤ) ^ M' ∣
        ∑ k ∈ Finset.range (d' + 1), (d'.choose k : ℤ) * c' k * (x - (N : ℤ)) ^ k :=
      hdiv' (x - (N : ℤ))
    have htot : (p : ℤ) ^ M ∣
        (p : ℤ) * (∏ i ∈ Finset.range N, (x - (i : ℤ))) *
          ∑ k ∈ Finset.range (d' + 1), (d'.choose k : ℤ) * c' k * (x - (N : ℤ)) ^ k := by
      dsimp only [M]; rw [pow_add]
      exact mul_dvd_mul h1 h2
    obtain ⟨q, hq⟩ := htot
    exact ⟨(q : pLocalSubring p), by rw [hq]; push_cast; rfl⟩
  -- Approximate `cLoc k` (`k < d`) by integers mod `p ^ M`, keeping `cInt d = p * c' d'`
  let cInt : ℕ → ℤ := fun k =>
    if k = d then (p : ℤ) * c' d' else Classical.choose (exists_int_sub_dvd_pow (cLoc k) M)
  have hcInt_d : cInt d = (p : ℤ) * c' d' := by simp [cInt]
  have hcInt_approx : ∀ k : ℕ, ((p : pLocalSubring p) ^ M) ∣ (cLoc k - (cInt k : pLocalSubring p)) := by
    intro k
    by_cases hkd : k = d
    · subst hkd
      rw [hcLoc_d, hcInt_d]
      have hcast : (((p : ℤ) * c' d' : ℤ) : pLocalSubring p) =
          (p : pLocalSubring p) * (c' d' : pLocalSubring p) := by push_cast; rfl
      rw [hcast, sub_self]
      exact dvd_zero _
    · simp only [cInt, ite_eq_right_iff.2 (fun h => absurd h hkd)]
      exact Classical.choose_spec (exists_int_sub_dvd_pow (cLoc k) M)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨cInt, ?_, ?_, fun x => ?_⟩
  · rw [hcInt_d]
    intro hdvd
    rw [pow_succ'] at hdvd
    exact hnd' ((mul_dvd_mul_iff_left hp0).1 hdvd)
  · rw [hcInt_d, pow_succ']
    exact mul_dvd_mul_left (p : ℤ) hd's
  · apply intCast_dvd_pow_of_pLocalSubring (p := p)
    have hdiff : Floc.eval (x : pLocalSubring p) -
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cInt k * x ^ k : ℤ) : pLocalSubring p) =
        ∑ k ∈ Finset.range (d + 1),
          (((d.choose k : ℕ) : pLocalSubring p) * (x : pLocalSubring p) ^ k) *
            (cLoc k - (cInt k : pLocalSubring p)) := by
      dsimp only [Floc]
      change Polynomial.evalRingHom (x : pLocalSubring p) _ - _ = _
      rw [map_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      ring
    have hdiff_dvd : ((p : pLocalSubring p) ^ M) ∣
        Floc.eval (x : pLocalSubring p) -
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cInt k * x ^ k : ℤ) : pLocalSubring p) := by
      rw [hdiff]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hcInt_approx k) _
    have hres := dvd_sub (hFloc_dvd x) hdiff_dvd
    simpa only [sub_sub_cancel] using hres

/-- Factorial additivity for carry-free blocks `a * p ^ L + m` (`a < p`, `m < p ^ L`). -/
private lemma padicValNat_factorial_mul_pow_add {p L a m : ℕ} [hp : Fact p.Prime]
    (hap : a < p) (hm : m < p ^ L) :
    padicValNat p (Nat.factorial (a * p ^ L + m)) =
      padicValNat p (Nat.factorial (a * p ^ L)) + padicValNat p (Nat.factorial m) := by
  have hcf : ¬ p ∣ (a * p ^ L + m).choose (a * p ^ L) := not_dvd_choose_mul_pow_add hap hm
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a * p ^ L) m)
  rw [Nat.add_sub_cancel_left] at hfac
  have hch_ne : (a * p ^ L + m).choose (a * p ^ L) ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right _ _))
  have hval0 : multiplicity p ((a * p ^ L + m).choose (a * p ^ L)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos
    have h1 : p ^ 1 ∣ (a * p ^ L + m).choose (a * p ^ L) :=
      (multiplicity_dvd_iff 1 _).2 (Or.inr (by omega))
    exact hcf (by simpa using h1)
  simp only [Nat.padicValNat_def]
  rw [← hfac, Nat.multiplicity_mul (mul_ne_zero hch_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.multiplicity_mul hch_ne (Nat.factorial_ne_zero _), hval0, zero_add]

/-- **Part 5B (Factorial-Form Clamped-Step Lower Bound)**:
If `p * r' < p ^ L`, the inductive lower bound assembles directly into
`(s + 1) + v_p((a * p ^ L + p * r')!)`. -/
theorem odd_sLevel_lower_of_clamped_step_factorial {p L a d' s r' : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hap : a < p) (hd' : d' < p ^ L) (hr' : p * r' < p ^ L)
    (h : HasSLevelFixedDivisor p d' s (s + padicValNat p (Nat.factorial (p * r')))) :
    HasSLevelFixedDivisor p (a * p ^ L + d') (s + 1)
      ((s + 1) + padicValNat p (Nat.factorial (a * p ^ L + p * r'))) := by
  have hstep := odd_sLevel_lower_of_clamped_step hL ha1 hap hd' h
  have hadd := padicValNat_factorial_mul_pow_add (p := p) (L := L) hap hr'
  have hexp : 1 + padicValNat p (a * p ^ L).factorial + (s + padicValNat p (p * r').factorial) =
      (s + 1) + padicValNat p (a * p ^ L + p * r').factorial := by omega
  rwa [hexp] at hstep

/-- Universal bound `p * sLevelExcessRadix p d s ≤ d` for every base `p ≥ 2` and all `d, s`. -/
theorem mul_sLevelExcessRadix_le {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    p * sLevelExcessRadix p d s ≤ d := by
  unfold sLevelExcessRadix
  dsimp only
  set d' := (clampStep p)^[s] d
  have hle : d' ≤ d := clampStep_iter_le hp d s
  obtain ⟨q, hq⟩ := dvd_sub_clampStep_iter hp d s
  have hmul_sub : p * ((d - d') / p) = d - d' := by
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  have hmul_ex : p * excessRadixSum p d' ≤ d' := by
    rcases Nat.eq_zero_or_pos (excessRadixSum p d') with h0 | hpos
    · simp [h0]
    · exact le_of_lt (mul_excessRadixSum_lt hp hpos)
  rw [mul_add, hmul_sub]
  omega

/-- **Part 5B (Conditional Inductive `sLevelPrecisionExp` Lower Bound whenever `clampStep` strips the top digit)**:
Given a level-`s` witness on `d' < p ^ L`, lifts it to level `s + 1` on `a * p ^ L + d'` whenever
`clampStep p (a * p ^ L + d') = d'` (which holds for all `L = 1` and all `L ≥ 2` with `b ≤ a`).
Note: for `s = 0` this yields an unconditional `s = 1` lower bound via `hasSLevelFixedDivisor_zero_iff`
(see `odd_sLevel_lower_one_of_clamp_eq_rem`); for `s ≥ 2`, the step requires the level-`s`
hypothesis on `d'` (multi-step chains entering `L = 2, b > a, t > 0` or `L ≥ 3, b > a` remain open
for odd `p`). -/
theorem odd_sLevel_lower_of_clamp_eq_rem {p L a d' s : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hap : a < p) (hd' : d' < p ^ L)
    (hcl : clampStep p (a * p ^ L + d') = d')
    (h : HasSLevelFixedDivisor p d' s (sLevelPrecisionExp p d' s)) :
    HasSLevelFixedDivisor p (a * p ^ L + d') (s + 1)
      (sLevelPrecisionExp p (a * p ^ L + d') (s + 1)) := by
  have hr'_lt : p * sLevelExcessRadix p d' s < p ^ L :=
    lt_of_le_of_lt (mul_sLevelExcessRadix_le hp.out.two_le d' s) hd'
  have hstep := odd_sLevel_lower_of_clamped_step_factorial hL ha1 hap hd' hr'_lt h
  have hpr_eq : p * sLevelExcessRadix p (a * p ^ L + d') (s + 1) =
      a * p ^ L + p * sLevelExcessRadix p d' s := by
    rw [sLevelExcessRadix_succ hp.out.two_le, hcl, Nat.add_sub_cancel, mul_add]
    have hpow : a * p ^ L = p * (a * p ^ (L - 1)) := by
      have h1 : p ^ L = p * p ^ (L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ']
      rw [h1]; ring
    rw [hpow, Nat.mul_div_cancel_left _ hp.out.pos]
  unfold sLevelPrecisionExp
  rwa [hpr_eq]

/-- **Part 5B Corollary (Unconditional `s = 1` Lower Bound whenever `clampStep` strips the top digit)**:
Gluing `odd_sLevel_lower_of_clamp_eq_rem` to `hasSLevelFixedDivisor_zero_iff` (`DISC-0032` at
`s = 0`) proves `HasSLevelFixedDivisor p (a * p ^ L + d') 1 (sLevelPrecisionExp p (a * p ^ L + d') 1)`
unconditionally for every prime `p`, `L ≥ 1`, `1 ≤ a < p`, and `d' < p ^ L` satisfying
`clampStep p (a * p ^ L + d') = d'` (covering ALL `L = 1` and ALL `L ≥ 2` with `b ≤ a`). -/
theorem odd_sLevel_lower_one_of_clamp_eq_rem {p L a d' : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (ha1 : 1 ≤ a) (hap : a < p) (hd' : d' < p ^ L)
    (hcl : clampStep p (a * p ^ L + d') = d') :
    HasSLevelFixedDivisor p (a * p ^ L + d') 1
      (sLevelPrecisionExp p (a * p ^ L + d') 1) := by
  refine odd_sLevel_lower_of_clamp_eq_rem hL ha1 hap hd' hcl ?_
  rw [sLevelPrecisionExp_zero, hasSLevelFixedDivisor_zero_iff]

/-- **Part 5C (Exact `sLevelPrecisionExp` Lower Bound for ALL `d < p ^ 2`, ALL primes `p`, ALL `s`)**:
Covers the entire `L ≤ 1` regime unconditionally for every prime `p`. -/
theorem odd_sLevel_lower_lt_sq {p d s : ℕ} [hp : Fact p.Prime] (hd : d < p ^ 2) :
    HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  cases s with
  | zero =>
    rw [sLevelPrecisionExp_zero]
    obtain ⟨c, hcd, hdiv⟩ := (binomPoly_fixedDivisor_padic_exact (p := p) (d := d)).1
    refine ⟨c, ?_, by simp, hdiv⟩
    rw [hcd, pow_one]
    exact fun h => hp.out.not_dvd_one (by exact_mod_cast h)
  | succ s =>
    by_cases hdp : d < p
    · have hr0 : sLevelExcessRadix p d (s + 1) = 0 := by
        have hiter : ∀ k : ℕ, (clampStep p)^[k] d = d := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [clampStep, hdp]
        unfold sLevelExcessRadix; dsimp only
        rw [hiter, Nat.sub_self, Nat.zero_div, zero_add, excessRadixSum_eq_zero_iff hp2,
          (digitSum_eq_self_iff hp2 d).2 hdp]
        omega
      have hM : sLevelPrecisionExp p d (s + 1) = s + 1 := by
        unfold sLevelPrecisionExp
        rw [hr0, mul_zero, Nat.factorial_zero, Nat.padicValNat_def]
        have h0 : multiplicity p 1 = 0 := by
          apply Nat.eq_zero_of_le_zero
          by_contra hpos
          have h1 : p ^ 1 ∣ 1 := (multiplicity_dvd_iff 1 1).2 (Or.inr (by omega))
          exact hp.out.not_dvd_one (by simpa using h1)
        rw [h0, add_zero]
      rw [hM]
      refine ⟨fun k => if k = d then (p : ℤ) ^ (s + 1) else 0, ?_, by simp, fun x => ?_⟩
      · simp only [↓reduceIte]
        intro hdvd
        have hnat : p ^ (s + 2) ∣ p ^ (s + 1) := by exact_mod_cast hdvd
        have hle : p ^ (s + 2) ≤ p ^ (s + 1) := Nat.le_of_dvd (Nat.pow_pos hp.out.pos) hnat
        have hlt : p ^ (s + 1) < p ^ (s + 2) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)
        omega
      · rw [Finset.sum_eq_single d]
        · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
          exact dvd_mul_right _ _
        · intro k _ hkd; simp [hkd]
        · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) hnot
    · push Not at hdp
      set a := d / p
      set d' := d % p
      have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le hp.out.pos).2 (by omega)
      have hap : a < p := (Nat.div_lt_iff_lt_mul hp.out.pos).2 (by nlinarith)
      have hd'_lt : d' < p := Nat.mod_lt d hp.out.pos
      have hd_eq : d = a * p ^ 1 + d' := by
        dsimp only [a, d']
        have hdm := Nat.div_add_mod d p; rw [pow_one]; linarith
      have hcl : clampStep p d = d' := by
        unfold clampStep
        have hnot1 : ¬ d < p := by omega
        simp only [hnot1, hd, ↓reduceIte]
        rfl
      have hbase : HasSLevelFixedDivisor p d' s (s + padicValNat p (Nat.factorial (p * 0))) := by
        have hM0 : s + padicValNat p (Nat.factorial (p * 0)) = s := by
          rw [mul_zero, Nat.factorial_zero, Nat.padicValNat_def]
          have h0 : multiplicity p 1 = 0 := by
            apply Nat.eq_zero_of_le_zero
            by_contra hpos
            have h1 : p ^ 1 ∣ 1 := (multiplicity_dvd_iff 1 1).2 (Or.inr (by omega))
            exact hp.out.not_dvd_one (by simpa using h1)
          rw [h0, add_zero]
        rw [hM0]
        refine ⟨fun k => if k = d' then (p : ℤ) ^ s else 0, ?_, by simp, fun x => ?_⟩
        · simp only [↓reduceIte]
          intro hdvd
          have hnat : p ^ (s + 1) ∣ p ^ s := by exact_mod_cast hdvd
          have hle : p ^ (s + 1) ≤ p ^ s := Nat.le_of_dvd (Nat.pow_pos hp.out.pos) hnat
          have hlt : p ^ s < p ^ (s + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)
          omega
        · rw [Finset.sum_eq_single d']
          · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
            exact dvd_mul_right _ _
          · intro k _ hkd; simp [hkd]
          · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d')) hnot
      have hstep := odd_sLevel_lower_of_clamped_step_factorial (p := p) (L := 1)
        le_rfl ha1 hap (by simpa using hd'_lt) (by simp [hp.out.pos]) hbase
      have hr_d : sLevelExcessRadix p d (s + 1) = a := by
        rw [sLevelExcessRadix_succ hp2, hcl]
        have hsub : (d - d') / p = a := by
          have : d - d' = p * a := by rw [hd_eq, pow_one]; ring_nf; omega
          rw [this, Nat.mul_div_cancel_left _ hp.out.pos]
        have hr'0 : sLevelExcessRadix p d' s = 0 := by
          have hiter : ∀ k : ℕ, (clampStep p)^[k] d' = d' := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [clampStep, hd'_lt]
          unfold sLevelExcessRadix; dsimp only
          rw [hiter, Nat.sub_self, Nat.zero_div, zero_add, excessRadixSum_eq_zero_iff hp2,
            (digitSum_eq_self_iff hp2 d').2 hd'_lt]
          omega
        rw [hsub, hr'0, add_zero]
      have hM_eq : (s + 1) + padicValNat p (a * p ^ 1 + p * 0).factorial =
          sLevelPrecisionExp p d (s + 1) := by
        unfold sLevelPrecisionExp
        rw [hr_d, pow_one, mul_zero, add_zero, mul_comm a p]
      rw [← hd_eq, hM_eq] at hstep
      exact hstep

/-- **Part 5C (Complete Exactness for `d < p ^ 2`, ALL primes `p`, ALL `d < p ^ 2`, ALL `s : ℕ`)**:
Combines `odd_sLevel_lower_lt_sq` with `hasSLevelFixedDivisor_zero_iff` (at `s = 0`) and
`not_hasSLevelFixedDivisor_saturated_succ` (at `s ≥ 1`, since `d < p ^ 2 → nz_p(d + 1) ≤ 2`). -/
theorem binomPoly_sLevel_fixedDivisor_lt_sq_exact {p d s : ℕ} [hp : Fact p.Prime] (hd : d < p ^ 2) :
    HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s) ∧
      ¬ HasSLevelFixedDivisor p d s (sLevelPrecisionExp p d s + 1) := by
  refine ⟨odd_sLevel_lower_lt_sq hd, ?_⟩
  cases s with
  | zero =>
    rw [sLevelPrecisionExp_zero, hasSLevelFixedDivisor_zero_iff]
    omega
  | succ s =>
    have hp2 : 2 ≤ p := hp.out.two_le
    have hnz_le2 : ((Nat.digits p (d + 1)).filter (· ≠ 0)).length ≤ 2 := by
      by_cases hsq : d + 1 = p ^ 2
      · rw [hsq, sq, nz_mul_base hp2 p, nz_base hp2]
        omega
      · have hlt : d + 1 < p ^ 2 := by omega
        have hq_lt : (d + 1) / p < p := (Nat.div_lt_iff_lt_mul hp.out.pos).2 (by nlinarith)
        have hr_lt : (d + 1) % p < p := Nat.mod_lt (d + 1) hp.out.pos
        have hsplit : d + 1 = ((d + 1) / p) * p + (d + 1) % p := by
          have := Nat.div_add_mod (d + 1) p; linarith
        have hnz_lt : ∀ c < p, ((Nat.digits p c).filter (· ≠ 0)).length ≤ 1 := by
          intro c hc
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · simp
          · rw [nz_of_pos_lt hpos hc]
        rw [hsplit, nz_add_mul_base hp2 _ _ hr_lt]
        have h1 := hnz_lt ((d + 1) / p) hq_lt
        have h2 := hnz_lt ((d + 1) % p) hr_lt
        omega
    exact not_hasSLevelFixedDivisor_saturated_succ (by omega)

/-! ### Section 5B (Bonus): Exact Odd-`p` Lower Bound at `L = 2, t = 0` (`1 ≤ a < b < p`, `s = 1`) -/

/-- Exact `p`-adic valuation classification for `d = a * p ^ 2 + b * p` (`1 ≤ a < b < p`):
`padicValNat p (d.choose k) ≤ 2`, and `= 2` implies `k % p ≠ 0 ∧ b ≤ k / p % p`. -/
private lemma padicValNat_choose_L2_zero_tail {p a b k : ℕ} [hp : Fact p.Prime]
    (hab : a < b) (hbp : b < p) (hk : k ≤ a * p ^ 2 + b * p) :
    padicValNat p ((a * p ^ 2 + b * p).choose k) ≤ 2 ∧
      (padicValNat p ((a * p ^ 2 + b * p).choose k) = 2 → k % p ≠ 0 ∧ b ≤ k / p % p) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set d := a * p ^ 2 + b * p
  set k₀ := k % p
  set k₁ := k / p % p
  set k₂ := k / p ^ 2
  have hk₀_lt : k₀ < p := Nat.mod_lt k hp.out.pos
  have hk₁_lt : k₁ < p := Nat.mod_lt (k / p) hp.out.pos
  have hk_eq : k = k₂ * p ^ 2 + k₁ * p + k₀ := by
    dsimp only [k₀, k₁, k₂]
    have h1 := Nat.div_add_mod k p
    have h2 := Nat.div_add_mod (k / p) p
    have h3 : k / p / p = k / p ^ 2 := by rw [Nat.div_div_eq_div_mul, ← sq]
    rw [h3] at h2
    have hsq : p ^ 2 = p * p := sq p
    nlinarith
  have hk₂_le : k₂ ≤ a := by
    dsimp only [k₂]
    have hlt : k / p ^ 2 < a + 1 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.out.pos)]
      have hbp_lt : b * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hbp hp.out.pos
      dsimp only [d] at hk
      linarith
    omega
  -- Helper: digitSum of `x * p^2 + y * p + z` for `x, y, z < p` is `x + y + z`
  have hds3 : ∀ x y z : ℕ, x < p → y < p → z < p → digitSum p (x * p ^ 2 + y * p + z) = x + y + z := by
    intro x y z hx hy hz
    have hsplit : ∀ n : ℕ, digitSum p n = n % p + digitSum p (n / p) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [digitSum]
      · unfold digitSum; rw [Nat.digits_def' hp.out.one_lt hn, List.sum_cons]
    have h1 : x * p ^ 2 + y * p + z = p * (p * x + y) + z := by ring
    rw [h1, hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hz, Nat.mul_add_div hp.out.pos,
      Nat.div_eq_of_lt hz, add_zero, hsplit (p * x + y), Nat.mul_add_mod, Nat.mod_eq_of_lt hy,
      Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt hy, add_zero, (digitSum_eq_self_iff hp2 x).2 hx]
    omega
  have hds_d : digitSum p d = a + b := by
    have := hds3 a b 0 (by omega) hbp hp.out.pos
    simpa [d] using this
  have hds_k : digitSum p k = k₂ + k₁ + k₀ := by
    rw [hk_eq]; exact hds3 k₂ k₁ k₀ (by omega) hk₁_lt hk₀_lt
  have hkum := padicValNat_choose_digitSum (p := p) (n := d) (k := k) hk
  rw [hds_d, hds_k] at hkum
  by_cases hk0 : k₀ = 0
  · by_cases hk1 : k₁ ≤ b
    · have hsub : d - k = (a - k₂) * p ^ 2 + (b - k₁) * p + 0 := by
        dsimp only [d]; rw [hk_eq, hk0, add_zero, add_zero]
        have h1 : k₂ * p ^ 2 + (a - k₂) * p ^ 2 = a * p ^ 2 := by rw [← add_mul, Nat.add_sub_of_le hk₂_le]
        have h2 : k₁ * p + (b - k₁) * p = b * p := by rw [← add_mul, Nat.add_sub_of_le hk1]
        omega
      have hds_dk : digitSum p (d - k) = (a - k₂) + (b - k₁) := by
        have h1 : a - k₂ < p := lt_of_le_of_lt (Nat.sub_le a k₂) (lt_trans hab hbp)
        have h2 : b - k₁ < p := lt_of_le_of_lt (Nat.sub_le b k₁) hbp
        rw [hsub, hds3 (a - k₂) (b - k₁) 0 h1 h2 hp.out.pos, add_zero]
      rw [hds_dk] at hkum
      have hmul0 : (p - 1) * padicValNat p (d.choose k) = 0 := by omega
      have hv0 : padicValNat p (d.choose k) = 0 := (mul_eq_zero.1 hmul0).resolve_left (by omega)
      exact ⟨by omega, fun h => by omega⟩
    · push Not at hk1
      have hk₂_lt : k₂ < a := by
        by_contra hge
        have heq : k₂ = a := by omega
        have : a * p ^ 2 + b * p < k := by
          rw [hk_eq, heq]
          have : b * p < k₁ * p := Nat.mul_lt_mul_of_pos_right hk1 hp.out.pos
          omega
        omega
      have hsub : d - k = (a - 1 - k₂) * p ^ 2 + (p + b - k₁) * p + 0 := by
        dsimp only [d]; rw [hk_eq, hk0, add_zero, add_zero]
        have h1 : (a - 1 - k₂) * p ^ 2 + k₂ * p ^ 2 + p ^ 2 = a * p ^ 2 := by
          have : (a - 1 - k₂) + k₂ + 1 = a := by omega
          calc (a - 1 - k₂) * p ^ 2 + k₂ * p ^ 2 + p ^ 2
              = ((a - 1 - k₂) + k₂ + 1) * p ^ 2 := by ring
            _ = a * p ^ 2 := by rw [this]
        have h2 : (p + b - k₁) * p + k₁ * p = p ^ 2 + b * p := by
          calc (p + b - k₁) * p + k₁ * p = ((p + b - k₁) + k₁) * p := by ring
            _ = (p + b) * p := by rw [Nat.sub_add_cancel (by omega)]
            _ = p ^ 2 + b * p := by ring
        omega
      have hds_dk : digitSum p (d - k) = (a - 1 - k₂) + (p + b - k₁) := by
        have h1 : a - 1 - k₂ < p := lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le a 1) (lt_trans hab hbp))
        have h2 : p + b - k₁ < p := by omega
        rw [hsub, hds3 (a - 1 - k₂) (p + b - k₁) 0 h1 h2 hp.out.pos, add_zero]
      rw [hds_dk] at hkum
      have hmul1 : (p - 1) * padicValNat p (d.choose k) = (p - 1) * 1 := by omega
      have hv1 : padicValNat p (d.choose k) = 1 := Nat.mul_left_cancel (by omega : 0 < p - 1) hmul1
      exact ⟨by omega, fun h => by omega⟩
  · by_cases hk1 : k₁ < b
    · have hsub : d - k = (a - k₂) * p ^ 2 + (b - 1 - k₁) * p + (p - k₀) := by
        dsimp only [d]; rw [hk_eq]
        have h1 : k₂ * p ^ 2 + (a - k₂) * p ^ 2 = a * p ^ 2 := by rw [← add_mul, Nat.add_sub_of_le hk₂_le]
        have h2 : (b - 1 - k₁) * p + k₁ * p + p = b * p := by
          have : (b - 1 - k₁) + k₁ + 1 = b := by omega
          calc (b - 1 - k₁) * p + k₁ * p + p = ((b - 1 - k₁) + k₁ + 1) * p := by ring
            _ = b * p := by rw [this]
        omega
      have hds_dk : digitSum p (d - k) = (a - k₂) + (b - 1 - k₁) + (p - k₀) := by
        have h1 : a - k₂ < p := lt_of_le_of_lt (Nat.sub_le a k₂) (lt_trans hab hbp)
        have h2 : b - 1 - k₁ < p := lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le b 1) hbp)
        have h3 : p - k₀ < p := by omega
        rw [hsub, hds3 (a - k₂) (b - 1 - k₁) (p - k₀) h1 h2 h3]
      rw [hds_dk] at hkum
      have hmul1 : (p - 1) * padicValNat p (d.choose k) = (p - 1) * 1 := by omega
      have hv1 : padicValNat p (d.choose k) = 1 := Nat.mul_left_cancel (by omega : 0 < p - 1) hmul1
      exact ⟨by omega, fun h => by omega⟩
    · push Not at hk1
      have hk₂_lt : k₂ < a := by
        by_contra hge
        have heq : k₂ = a := by omega
        have : a * p ^ 2 + b * p < k := by
          rw [hk_eq, heq]
          have : b * p ≤ k₁ * p := Nat.mul_le_mul_right p hk1
          omega
        omega
      have hsub : d - k = (a - 1 - k₂) * p ^ 2 + (p + b - 1 - k₁) * p + (p - k₀) := by
        dsimp only [d]; rw [hk_eq]
        have h1 : (a - 1 - k₂) * p ^ 2 + k₂ * p ^ 2 + p ^ 2 = a * p ^ 2 := by
          have : (a - 1 - k₂) + k₂ + 1 = a := by omega
          calc (a - 1 - k₂) * p ^ 2 + k₂ * p ^ 2 + p ^ 2
              = ((a - 1 - k₂) + k₂ + 1) * p ^ 2 := by ring
            _ = a * p ^ 2 := by rw [this]
        have h2 : (p + b - 1 - k₁) * p + k₁ * p + p = p ^ 2 + b * p := by
          have : (p + b - 1 - k₁) + k₁ + 1 = p + b := by omega
          calc (p + b - 1 - k₁) * p + k₁ * p + p = ((p + b - 1 - k₁) + k₁ + 1) * p := by ring
            _ = (p + b) * p := by rw [this]
            _ = p ^ 2 + b * p := by ring
        omega
      have hds_dk : digitSum p (d - k) = (a - 1 - k₂) + (p + b - 1 - k₁) + (p - k₀) := by
        have h1 : a - 1 - k₂ < p := lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le a 1) (lt_trans hab hbp))
        have h2 : p + b - 1 - k₁ < p := by omega
        have h3 : p - k₀ < p := by omega
        rw [hsub, hds3 (a - 1 - k₂) (p + b - 1 - k₁) (p - k₀) h1 h2 h3]
      rw [hds_dk] at hkum
      have hmul2 : (p - 1) * padicValNat p (d.choose k) = (p - 1) * 2 := by omega
      have hv2 : padicValNat p (d.choose k) = 2 := Nat.mul_left_cancel (by omega : 0 < p - 1) hmul2
      exact ⟨by omega, fun _ => ⟨hk0, hk1⟩⟩

/-- In `𝔽_p[X]`, `∏ i < p, (X - i) = X ^ p - X`. -/
private lemma prod_X_sub_nat_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (i : ZMod p)) =
      Polynomial.X ^ p - Polynomial.X := by
  set P : Polynomial (ZMod p) := ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (i : ZMod p))
  set Q : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = p := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hQ_monic : Q.Monic := by
    dsimp only [Q]
    exact (Polynomial.monic_X_pow p).sub_of_left
      (by simp only [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast hp.out.one_lt)
  have hQ_deg : Q.natDegree = p := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hp.out.one_lt),
      Polynomial.natDegree_X_pow]
  -- Show `P ∣ Q` by induction on `n ≤ p`
  have hdvd : ∀ n ≤ p, (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ZMod p))) ∣ Q := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨R, hR⟩ := ih (by omega)
      have hQn : Q.eval (n : ZMod p) = 0 := by
        dsimp only [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ZMod.pow_card, sub_self]
      rw [hR, Polynomial.eval_mul, Polynomial.eval_prod] at hQn
      have hprod_ne : ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ZMod p)).eval (n : ZMod p) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        rw [Finset.mem_range] at hi
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        intro heq
        have hv1 : ((n : ZMod p)).val = n := ZMod.val_natCast_of_lt (by omega)
        have hv2 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt (by omega)
        rw [heq] at hv1
        omega
      have hRn : R.IsRoot (n : ZMod p) := (mul_eq_zero.1 hQn).resolve_left hprod_ne
      obtain ⟨R', hR'⟩ := Polynomial.dvd_iff_isRoot.2 hRn
      exact ⟨R', by rw [Finset.prod_range_succ, mul_assoc, ← hR', hR]⟩
  obtain ⟨U, hU⟩ := hdvd p le_rfl
  have hU_ne : U ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hU, h0, mul_zero])
  have hU_deg : U.natDegree = 0 := by
    have h1 := hP_monic.natDegree_mul' hU_ne
    rw [← hU, hQ_deg, hP_deg] at h1
    omega
  have hU_lc : U.leadingCoeff = 1 := by
    have h1 : Q.leadingCoeff = P.leadingCoeff * U.leadingCoeff := by
      rw [hU, Polynomial.leadingCoeff_mul]
    rw [hQ_monic.leadingCoeff, hP_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hU1 : U = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hU_deg]
    rw [Polynomial.leadingCoeff, hU_deg] at hU_lc
    rw [hU_lc, map_one]
  rw [hU, hU1, mul_one]

/-- Homogenized binomial cancellation identity in `ℤ[X]`:
`(X ^ p - X) ^ M * ∑ j ≤ a, ((M - 1 + j).choose j) * X ^ ((a - j) * p + j)` equals
`X ^ ((M + a) * p) + Q_M` where every nonzero monomial `X ^ e` of `Q_M` satisfies
`∃ m, a + 1 ≤ m ∧ m ≤ M + a ∧ e = (M + a - m) * p + m`. -/
private lemma homogenized_binom_cancel (p a : ℕ) :
    ∀ M ≥ 1,
      let H : Polynomial ℤ :=
        ∑ j ∈ Finset.range (a + 1),
          Polynomial.C (((M - 1 + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)
      ∃ Q : Polynomial ℤ,
        (Polynomial.X ^ p - Polynomial.X) ^ M * H = Polynomial.X ^ ((M + a) * p) + Q ∧
        ∀ e : ℕ, Q.coeff e ≠ 0 → ∃ m : ℕ, a + 1 ≤ m ∧ m ≤ M + a ∧ e = (M + a - m) * p + m := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ M ih =>
    intro _
    dsimp only
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · -- `M = 0`, so exponent is `1`: `(X ^ p - X) * ∑ j ≤ a, X ^ ((a - j) * p + j) = X ^ ((1 + a) * p) - X ^ (a + 1)`
      refine ⟨-Polynomial.X ^ (a + 1), ?_, ?_⟩
      · rw [pow_one, sub_mul, Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.range (a + 1),
              Polynomial.X ^ p * (Polynomial.C ((j.choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)) =
            Polynomial.X ^ ((1 + a) * p) +
              ∑ j ∈ Finset.range a, Polynomial.X ^ ((a - j) * p + (j + 1)) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.sub_zero, add_zero]
          rw [add_comm, ← pow_add, show p + a * p = (1 + a) * p by ring]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [← pow_add]
          congr 1
          have : a - (j + 1) + 1 = a - j := by omega
          calc p + ((a - (j + 1)) * p + (j + 1)) = ((a - (j + 1)) + 1) * p + (j + 1) := by ring
            _ = (a - j) * p + (j + 1) := by rw [this]
        have h2 : ∑ j ∈ Finset.range (a + 1),
              Polynomial.X * (Polynomial.C ((j.choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)) =
            (∑ j ∈ Finset.range a, Polynomial.X ^ ((a - j) * p + (j + 1))) + Polynomial.X ^ (a + 1) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.sub_self, zero_mul, zero_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by rw [← pow_succ']; ring_nf
          · rw [← pow_succ']
        simp only [Nat.sub_self, zero_add]
        rw [h1, h2]
        ring
      · intro e he
        rw [Polynomial.coeff_neg, Polynomial.coeff_X_pow] at he
        by_cases hea : e = a + 1
        · refine ⟨a + 1, le_rfl, by omega, ?_⟩
          have h0 : 0 + 1 + a - (a + 1) = 0 := by omega
          rw [h0, zero_mul, zero_add, hea]
        · simp [hea] at he
    · -- `M ≥ 1`: telescope `(X ^ p - X) * H(M + 1) = X ^ p * H(M) - C ((M + a).choose a) * X ^ (a + 1)`
      obtain ⟨QM, hQM_eq, hQM_supp⟩ := ih hM
      let HM : Polynomial ℤ :=
        ∑ j ∈ Finset.range (a + 1),
          Polynomial.C (((M - 1 + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)
      let HM1 : Polynomial ℤ :=
        ∑ j ∈ Finset.range (a + 1),
          Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)
      have htelescope : (Polynomial.X ^ p - Polynomial.X) * HM1 =
          Polynomial.X ^ p * HM - Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) := by
        dsimp only [HM, HM1]
        rw [sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have hL1 : ∑ j ∈ Finset.range (a + 1),
              Polynomial.X ^ p * (Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)) =
            Polynomial.X ^ ((a + 1) * p) +
              ∑ j ∈ Finset.range a,
                Polynomial.C (((M + (j + 1)).choose (j + 1) : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1)) := by
          rw [Finset.sum_range_succ']
          simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.sub_zero]
          rw [add_comm, ← pow_add, show p + a * p = (a + 1) * p by ring]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hsub : a - (j + 1) + 1 = a - j := by omega
          calc Polynomial.X ^ p * (Polynomial.C (((M + (j + 1)).choose (j + 1) : ℤ)) *
                  Polynomial.X ^ ((a - (j + 1)) * p + (j + 1)))
              = Polynomial.C (((M + (j + 1)).choose (j + 1) : ℤ)) *
                  (Polynomial.X ^ p * Polynomial.X ^ ((a - (j + 1)) * p + (j + 1))) := by ring
            _ = Polynomial.C (((M + (j + 1)).choose (j + 1) : ℤ)) *
                  Polynomial.X ^ ((a - j) * p + (j + 1)) := by
                rw [← pow_add]; congr 2
                calc p + ((a - (j + 1)) * p + (j + 1)) = ((a - (j + 1)) + 1) * p + (j + 1) := by ring
                  _ = (a - j) * p + (j + 1) := by rw [hsub]
        have hL2 : ∑ j ∈ Finset.range (a + 1),
              Polynomial.X * (Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)) =
            (∑ j ∈ Finset.range a,
              Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1))) +
              Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, zero_mul, zero_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by
              calc Polynomial.X * (Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j))
                  = Polynomial.C (((M + j).choose j : ℤ)) * (Polynomial.X * Polynomial.X ^ ((a - j) * p + j)) := by ring
                _ = Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1)) := by
                    rw [← pow_succ']; ring_nf
          · calc Polynomial.X * (Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ a)
                = Polynomial.C (((M + a).choose a : ℤ)) * (Polynomial.X * Polynomial.X ^ a) := by ring
              _ = Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) := by rw [← pow_succ']
        have hR : ∑ j ∈ Finset.range (a + 1),
              Polynomial.X ^ p * (Polynomial.C (((M - 1 + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)) =
            Polynomial.X ^ ((a + 1) * p) +
              ∑ j ∈ Finset.range a,
                Polynomial.C (((M - 1 + (j + 1)).choose (j + 1) : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1)) := by
          rw [Finset.sum_range_succ']
          simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.sub_zero]
          rw [add_comm, ← pow_add, show p + a * p = (a + 1) * p by ring]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hsub : a - (j + 1) + 1 = a - j := by omega
          calc Polynomial.X ^ p * (Polynomial.C (((M - 1 + (j + 1)).choose (j + 1) : ℤ)) *
                  Polynomial.X ^ ((a - (j + 1)) * p + (j + 1)))
              = Polynomial.C (((M - 1 + (j + 1)).choose (j + 1) : ℤ)) *
                  (Polynomial.X ^ p * Polynomial.X ^ ((a - (j + 1)) * p + (j + 1))) := by ring
            _ = Polynomial.C (((M - 1 + (j + 1)).choose (j + 1) : ℤ)) *
                  Polynomial.X ^ ((a - j) * p + (j + 1)) := by
                rw [← pow_add]; congr 2
                calc p + ((a - (j + 1)) * p + (j + 1)) = ((a - (j + 1)) + 1) * p + (j + 1) := by ring
                  _ = (a - j) * p + (j + 1) := by rw [hsub]
        have hdiff : (∑ j ∈ Finset.range a,
              Polynomial.C (((M + (j + 1)).choose (j + 1) : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1))) -
            (∑ j ∈ Finset.range a,
              Polynomial.C (((M + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1))) =
            ∑ j ∈ Finset.range a,
              Polynomial.C (((M - 1 + (j + 1)).choose (j + 1) : ℤ)) * Polynomial.X ^ ((a - j) * p + (j + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpas : (M + (j + 1)).choose (j + 1) = (M + j).choose j + (M + j).choose (j + 1) := by
            rw [show M + (j + 1) = (M + j) + 1 by omega, Nat.choose_succ_succ]
          have hidx : M - 1 + (j + 1) = M + j := by omega
          rw [hidx, hpas, Nat.cast_add, map_add]
          ring
        rw [hL1, hL2, hR]
        linear_combination hdiff
      refine ⟨Polynomial.X ^ p * QM -
        Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) * (Polynomial.X ^ p - Polynomial.X) ^ M,
        ?_, ?_⟩
      · have hsimp : M + 1 - 1 = M := by omega
        simp only [hsimp]
        calc (Polynomial.X ^ p - Polynomial.X) ^ (M + 1) * HM1
            = (Polynomial.X ^ p - Polynomial.X) ^ M * ((Polynomial.X ^ p - Polynomial.X) * HM1) := by
              rw [pow_succ]; ring
          _ = (Polynomial.X ^ p - Polynomial.X) ^ M *
                (Polynomial.X ^ p * HM - Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1)) := by
              rw [htelescope]
          _ = Polynomial.X ^ p * ((Polynomial.X ^ p - Polynomial.X) ^ M * HM) -
                Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) * (Polynomial.X ^ p - Polynomial.X) ^ M := by
              ring
          _ = Polynomial.X ^ p * (Polynomial.X ^ ((M + a) * p) + QM) -
                Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) * (Polynomial.X ^ p - Polynomial.X) ^ M := by
              rw [hQM_eq]
          _ = Polynomial.X ^ ((M + 1 + a) * p) +
                (Polynomial.X ^ p * QM -
                  Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) * (Polynomial.X ^ p - Polynomial.X) ^ M) := by
              rw [mul_add, ← pow_add, show p + (M + a) * p = (M + 1 + a) * p by ring]
              ring
      · intro e he
        rw [Polynomial.coeff_sub] at he
        by_cases h1 : (Polynomial.X ^ p * QM).coeff e ≠ 0
        · rw [Polynomial.coeff_X_pow_mul'] at h1
          by_cases hpe : p ≤ e
          · simp only [hpe, ↓reduceIte] at h1
            obtain ⟨m, hm1, hm2, heq⟩ := hQM_supp (e - p) h1
            refine ⟨m, hm1, by omega, ?_⟩
            have : M + 1 + a - m = (M + a - m) + 1 := by omega
            rw [this]
            calc e = (e - p) + p := (Nat.sub_add_cancel hpe).symm
              _ = ((M + a - m) * p + m) + p := by rw [heq]
              _ = ((M + a - m) + 1) * p + m := by ring
          · simp [hpe] at h1
        · push Not at h1
          rw [h1, zero_sub, neg_ne_zero] at he
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum] at he
          change (Polynomial.lcoeff ℤ e) _ ≠ 0 at he
          rw [map_sum] at he
          obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          rw [Finset.mem_range] at ht
          simp only [Polynomial.lcoeff_apply] at hne
          have hterm : Polynomial.C (((M + a).choose a : ℤ)) * Polynomial.X ^ (a + 1) *
              ((Polynomial.X ^ p) ^ t * (-Polynomial.X) ^ (M - t) * (M.choose t : Polynomial ℤ)) =
              Polynomial.C (((M + a).choose a : ℤ) * (-1 : ℤ) ^ (M - t) * (M.choose t : ℤ)) *
                Polynomial.X ^ (t * p + (a + 1 + (M - t))) := by
            rw [← pow_mul, show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1 : ℤ) * Polynomial.X by simp,
              mul_pow, ← map_pow, ← map_natCast Polynomial.C, map_mul, map_mul, pow_add,
              pow_add, mul_comm p t]
            ring
          rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne
          split_ifs at hne with heq
          · refine ⟨a + 1 + (M - t), by omega, by omega, ?_⟩
            have hsub : M + 1 + a - (a + 1 + (M - t)) = t := by omega
            rw [hsub, ← heq]
          · simp at hne

/-- **Part 5D (Bonus — Exact Odd-`p` Lower Bound for `L = 2, t = 0`, `1 ≤ a < b < p`, `s = 1`)**:
Explicit polynomial `G(X) = (X)_{a*p^2 + (b-a)*p} * ∑_{j ≤ a} ((b-a-1+j).choose j) * X^{(a-j)*p + j}`
certifies `HasSLevelFixedDivisor p (a * p ^ 2 + b * p) 1 (sLevelPrecisionExp p (a * p ^ 2 + b * p) 1)`. -/
theorem odd_sLevel_lower_L2_zero_tail {p a b : ℕ} [hp : Fact p.Prime]
    (ha1 : 1 ≤ a) (hab : a < b) (hbp : b < p) :
    HasSLevelFixedDivisor p (a * p ^ 2 + b * p) 1
      (sLevelPrecisionExp p (a * p ^ 2 + b * p) 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set d := a * p ^ 2 + b * p
  set M := b - a
  have hM1 : 1 ≤ M := by omega
  set N := a * p ^ 2 + M * p
  have hd_eq : d = N + a * p := by
    have : M * p + a * p = b * p := by
      dsimp only [M]; rw [← add_mul, Nat.sub_add_cancel hab.le]
    dsimp only [d, N]; omega
  -- Step 1: Compute `p * sLevelExcessRadix p d 1 = N`
  have hd_ge_sq : p ^ 2 ≤ d := by
    dsimp only [d]
    have h1 : p ^ 2 ≤ a * p ^ 2 := Nat.le_mul_of_pos_left _ ha1
    omega
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pow_pos hp.out.pos) hd_ge_sq
  have hlog_d : Nat.log p d = 2 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by omega, Nat.ne_of_gt hd_pos⟩)]
    refine ⟨hd_ge_sq, ?_⟩
    dsimp only [d]
    have hbp_lt : b * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hbp hp.out.pos
    have ha_le : a * p ^ 2 ≤ (p - 1) * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h3 : (p - 1) * p ^ 2 + p ^ 2 = p ^ (2 + 1) := by
      rw [pow_succ' p 2]
      have : (p - 1 + 1) * p ^ 2 = p * p ^ 2 := by rw [Nat.sub_add_cancel hp.out.pos]
      linarith
    omega
  have hcl_d : clampStep p d = a * p := by
    obtain ⟨_, _, _, _, _, _, hcl⟩ := clampStep_decomp hp2 hd_ge_sq
    rw [hcl, hlog_d]
    have hbp_lt : b * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hbp hp.out.pos
    have hdiv2 : d / p ^ 2 = a := by
      dsimp only [d]; rw [mul_comm a, Nat.mul_add_div (Nat.pow_pos hp.out.pos),
        Nat.div_eq_of_lt hbp_lt, add_zero]
    have hmod2 : d % p ^ 2 = b * p := by
      dsimp only [d]; rw [mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hbp_lt]
    rw [hdiv2, hmod2]
    simp only [Nat.reduceSub, pow_one, Nat.mul_div_cancel _ hp.out.pos, Nat.mul_mod_left, add_zero]
    have hmin : min a b = a := min_eq_left hab.le
    rw [hmin]
  have hr_d1 : sLevelExcessRadix p d 1 = a * p + M := by
    rw [sLevelExcessRadix_succ hp2, sLevelExcessRadix_zero, hcl_d]
    have hsub : d - a * p = p * (a * p + M) := by
      have h1 : N = p * (a * p + M) := by dsimp only [N]; ring
      omega
    have hds_ap : digitSum p (a * p) = a := by
      have h1 := digitSum_mul_pow hp2 a 1
      rw [pow_one] at h1
      rw [h1, (digitSum_eq_self_iff hp2 a).2 (by omega)]
    have hrap0 : excessRadixSum p (a * p) = 0 := by
      rw [excessRadixSum_eq_zero_iff hp2, hds_ap]; omega
    rw [hsub, Nat.mul_div_cancel_left _ hp.out.pos, hrap0, add_zero]
  have hp_r : p * sLevelExcessRadix p d 1 = N := by
    rw [hr_d1]; dsimp only [N]; ring
  -- Step 2: Construct `G(X) = (X)_N * H(X) ∈ ℤ[X]`
  let P₁ : Polynomial ℤ := ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℤ))
  let H : Polynomial ℤ :=
    ∑ j ∈ Finset.range (a + 1),
      Polynomial.C (((M - 1 + j).choose j : ℤ)) * Polynomial.X ^ ((a - j) * p + j)
  let G : Polynomial ℤ := P₁ * H
  have hP₁_monic : P₁.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hP₁_deg : P₁.natDegree = N := by
    dsimp only [P₁]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hH_coeff : ∀ k : ℕ, H.coeff k =
      ∑ j ∈ Finset.range (a + 1), if k = (a - j) * p + j then ((M - 1 + j).choose j : ℤ) else 0 := by
    intro k
    dsimp only [H]
    change (Polynomial.lcoeff ℤ k) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
  have hH_deg_le : ∀ k > a * p, H.coeff k = 0 := by
    intro k hk
    rw [hH_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hle : (a - j) * p + j ≤ a * p := by
      have h1 : (a - j) * p + j * p = a * p := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : j ≤ j * p := Nat.le_mul_of_pos_right j hp.out.pos
      omega
    have hne : k ≠ (a - j) * p + j := by omega
    simp [hne]
  have hH_top : H.coeff (a * p) = 1 := by
    rw [hH_coeff, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hlt : (a - j) * p + j < a * p := by
        have h1 : (a - j) * p + j * p = a * p := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : j < j * p := by nlinarith
        omega
      have hne : a * p ≠ (a - j) * p + j := by omega
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.succ_pos a)) hnot
  have hH_deg : H.natDegree = a * p :=
    le_antisymm (by
      by_contra hgt; push Not at hgt
      by_cases hH0 : H = 0
      · simp [hH0] at hgt
      · exact Polynomial.leadingCoeff_ne_zero.2 hH0 (hH_deg_le H.natDegree hgt))
      (Polynomial.le_natDegree_of_ne_zero (by rw [hH_top]; exact one_ne_zero))
  have hH_monic : H.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg, hH_top]
  have hG_monic : G.Monic := hP₁_monic.mul hH_monic
  have hG_deg : G.natDegree = d := by
    rw [hP₁_monic.natDegree_mul' hH_monic.ne_zero, hP₁_deg, hH_deg, ← hd_eq]
  have hG_top : G.coeff d = 1 := by rw [← hG_deg]; exact hG_monic.leadingCoeff
  -- Step 3: Mod-`p` vanishing at every `k` with `k % p ≠ 0 ∧ b ≤ k / p % p`
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hG_modp : ∀ k : ℕ, k % p ≠ 0 → b ≤ k / p % p → (p : ℤ) ∣ G.coeff k := by
    intro k hk0 hk1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hgoal : (G.map φ).coeff k = ((G.coeff k : ℤ) : ZMod p) := Polynomial.coeff_map φ k
    rw [← hgoal]
    -- Compute `P₁.map φ = (X ^ p - X) ^ (a * p + M)`
    have hP₁_map : P₁.map φ = (Polynomial.X ^ p - Polynomial.X) ^ (a * p + M) := by
      have hfact : P₁ = ∏ j ∈ Finset.range (a * p + M),
          (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (i : ℤ))).comp
            (Polynomial.X - Polynomial.C ((j * p : ℕ) : ℤ)) := by
        dsimp only [P₁]
        rw [show N = (a * p + M) * p by dsimp only [N]; ring]
        exact prod_range_mul_falling (a * p + M) p
      rw [hfact, Polynomial.map_prod]
      have hterm : ∀ j ∈ Finset.range (a * p + M),
          ((∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (i : ℤ))).comp
            (Polynomial.X - Polynomial.C ((j * p : ℕ) : ℤ))).map φ =
          Polynomial.X ^ p - Polynomial.X := by
        intro j _
        rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have h0 : φ ((j * p : ℕ) : ℤ) = 0 := by
          change (((j * p : ℕ) : ℤ) : ZMod p) = 0
          rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [h0, map_zero, sub_zero, Polynomial.comp_X, Polynomial.map_prod]
        have hprod : (∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (i : ℤ)).map φ) =
            ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C (i : ZMod p)) :=
          Finset.prod_congr rfl fun i _ => by simp [φ]
        rw [hprod, prod_X_sub_nat_zmod_prime]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    -- Use `homogenized_binom_cancel`
    obtain ⟨QM, hQM_eq, hQM_supp⟩ := homogenized_binom_cancel p a M hM1
    have hpow_char : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ^ p =
        Polynomial.X ^ (p ^ 2) - Polynomial.X ^ p := by
      have : CharP (Polynomial (ZMod p)) p := Polynomial.charP
      rw [sub_pow_char, ← pow_mul, ← sq]
    have hG_map : G.map φ =
        (Polynomial.X ^ (p ^ 2) - Polynomial.X ^ p) ^ a *
          (Polynomial.X ^ (b * p) + QM.map φ) := by
      dsimp only [G]
      rw [Polynomial.map_mul, hP₁_map, pow_add, mul_comm a p, pow_mul, hpow_char, mul_assoc]
      congr 1
      have hmul_map := congr_arg (Polynomial.map φ) hQM_eq
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X] at hmul_map
      have hMa : M + a = b := Nat.sub_add_cancel hab.le
      rw [hMa] at hmul_map
      exact hmul_map
    rw [hG_map, sub_eq_add_neg, add_pow, Finset.sum_mul]
    change (Polynomial.lcoeff (ZMod p) k) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hr_le : r ≤ a := Nat.lt_succ_iff.1 hr
    have hcoeff_r : ((Polynomial.X ^ p ^ 2) ^ r * (-Polynomial.X ^ p) ^ (a - r) *
        (a.choose r : Polynomial (ZMod p)) * (Polynomial.X ^ (b * p) + QM.map φ)).coeff k =
        ((-1 : ZMod p) ^ (a - r) * (a.choose r : ZMod p)) *
          ((Polynomial.X ^ (r * p ^ 2 + (a - r) * p) * Polynomial.X ^ (b * p)).coeff k +
           (Polynomial.X ^ (r * p ^ 2 + (a - r) * p) * QM.map φ).coeff k) := by
      have hrew : (Polynomial.X ^ p ^ 2) ^ r * (-Polynomial.X ^ p) ^ (a - r) *
            (a.choose r : Polynomial (ZMod p)) * (Polynomial.X ^ (b * p) + QM.map φ) =
          Polynomial.C ((-1 : ZMod p) ^ (a - r) * (a.choose r : ZMod p)) *
            (Polynomial.X ^ (r * p ^ 2 + (a - r) * p) * Polynomial.X ^ (b * p) +
             Polynomial.X ^ (r * p ^ 2 + (a - r) * p) * QM.map φ) := by
        have hneg : (-Polynomial.X ^ p : Polynomial (ZMod p)) =
            Polynomial.C (-1 : ZMod p) * Polynomial.X ^ p := by simp
        rw [hneg, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← map_natCast Polynomial.C,
          map_mul, pow_add, mul_comm (p ^ 2) r, mul_comm p (a - r)]
        ring
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_add]
    simp only [Polynomial.lcoeff_apply]
    rw [hcoeff_r]
    have hpart1 : ((Polynomial.X : Polynomial (ZMod p)) ^ (r * p ^ 2 + (a - r) * p) *
        Polynomial.X ^ (b * p)).coeff k = 0 := by
      rw [← pow_add, Polynomial.coeff_X_pow]
      have hne : k ≠ r * p ^ 2 + (a - r) * p + b * p := by
        intro heq
        apply hk0
        rw [heq, show r * p ^ 2 + (a - r) * p + b * p = (r * p + (a - r) + b) * p by ring,
          Nat.mul_mod_left]
      simp [hne]
    have hpart2 : (Polynomial.X ^ (r * p ^ 2 + (a - r) * p) * QM.map φ).coeff k = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [Polynomial.coeff_map]
        by_contra hne
        have hQne : QM.coeff (k - (r * p ^ 2 + (a - r) * p)) ≠ 0 := fun h0 => hne (by simp [h0])
        obtain ⟨m, hm1, hm2, heq⟩ := hQM_supp _ hQne
        have hMa : M + a = b := Nat.sub_add_cancel hab.le
        rw [hMa] at hm2 heq
        have hk_form : k = r * p ^ 2 + ((a - r) + (b - m)) * p + m := by
          have := Nat.sub_add_cancel hle
          linarith
        have hmid_lt : (a - r) + (b - m) < b := by omega
        have hmid_lt_p : (a - r) + (b - m) < p := lt_trans hmid_lt hbp
        have hm_lt_p : m < p := lt_of_le_of_lt hm2 hbp
        have hk_div : k / p = r * p + ((a - r) + (b - m)) := by
          have hrew : k = p * (r * p + ((a - r) + (b - m))) + m := by rw [hk_form]; ring
          rw [hrew, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt hm_lt_p, add_zero]
        have hk_div_mod : k / p % p = (a - r) + (b - m) := by
          rw [hk_div, mul_comm r p, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_lt_p]
        omega
      · rfl
    rw [hpart1, hpart2, add_zero, mul_zero]
  -- Step 4: Build `cLoc k ∈ pLocalSubring p` with `cLoc d = p` and approximate modulo `p ^ (1 + v_p(N!))`
  have hmem : ∀ k : ℕ, ((p : ℤ) * G.coeff k : ℚ) / (d.choose k : ℚ) ∈ pLocalSubring p := by
    intro k
    by_cases hkd : k ≤ d
    · have hch_ne : d.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkd)
      obtain ⟨hv_le, hv_eq2⟩ := padicValNat_choose_L2_zero_tail hab hbp hkd
      by_cases hpg0 : (p : ℤ) * G.coeff k = 0
      · have hq0 : ((p : ℤ) * G.coeff k : ℚ) = 0 := by exact_mod_cast hpg0
        rw [hq0, zero_div]; exact (pLocalSubring p).zero_mem
      · have habs_ne : ((p : ℤ) * G.coeff k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hpg0
        have hmult : multiplicity p (d.choose k) ≤ multiplicity p ((p : ℤ) * G.coeff k).natAbs := by
          have hdv : padicValNat p (d.choose k) = multiplicity p (d.choose k) := Nat.padicValNat_def
          rw [← hdv]
          have hdvd_nat : p ^ padicValNat p (d.choose k) ∣ ((p : ℤ) * G.coeff k).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            interval_cases hv : padicValNat p (d.choose k)
            · simp
            · rw [pow_one]; exact dvd_mul_right p _
            · obtain ⟨hk0, hk1⟩ := hv_eq2 rfl
              have hpG : (p : ℤ) ∣ G.coeff k := hG_modp k hk0 hk1
              have hpG_nat : p ∣ (G.coeff k).natAbs := by
                have h1 : ((p : ℕ) : ℤ) ∣ ((G.coeff k).natAbs : ℤ) := by
                  simpa only [Int.dvd_natAbs] using hpG
                exact_mod_cast h1
              rw [sq]; exact Nat.mul_dvd_mul_left p hpG_nat
          rcases (multiplicity_dvd_iff _ _).1 hdvd_nat with h0 | hle
          · exact absurd h0 habs_ne
          · exact hle
        simpa only [Int.cast_mul, Int.cast_natCast] using
          int_div_nat_mem_pLocalSubring_of_multiplicity (p := p) hch_ne hmult
    · push Not at hkd
      rw [Nat.choose_eq_zero_of_lt hkd]; simp
  let cLoc : ℕ → pLocalSubring p := fun k => ⟨((p : ℤ) * G.coeff k : ℚ) / (d.choose k : ℚ), hmem k⟩
  have hcLoc_d : cLoc d = (p : pLocalSubring p) := by
    apply Subtype.ext
    change ((p : ℤ) * G.coeff d : ℚ) / (d.choose d : ℚ) = (p : ℚ)
    simp [hG_top]
  set E := sLevelPrecisionExp p d 1
  have hE_eq : E = 1 + padicValNat p N.factorial := by
    dsimp only [E, sLevelPrecisionExp]; rw [hp_r]
  let Floc : Polynomial (pLocalSubring p) :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (((d.choose k : ℕ) : pLocalSubring p) * cLoc k) * Polynomial.X ^ k
  have hFloc_eq : Floc.map (pLocalSubring p).subtype =
      Polynomial.C (p : ℚ) * G.map (Int.castRingHom ℚ) := by
    ext k
    change (Polynomial.lcoeff ℚ k) _ = (Polynomial.C (p : ℚ) * G.map (Int.castRingHom ℚ)).coeff k
    dsimp only [Floc]
    rw [Polynomial.map_sum, map_sum, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (Polynomial.lcoeff ℚ k)
          ((Polynomial.C (((d.choose j : ℕ) : pLocalSubring p) * cLoc j) * Polynomial.X ^ j).map
            (pLocalSubring p).subtype) =
        if k = j then (d.choose j : ℚ) * (cLoc j : ℚ) else 0 := by
      intro j _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp only [map_mul, map_natCast, mul_ite, mul_one, mul_zero]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    split_ifs with hk
    · have hch_ne : (d.choose k : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.1 hk)))
      change (d.choose k : ℚ) * (((p : ℤ) * G.coeff k : ℚ) / (d.choose k : ℚ)) = (p : ℚ) * (G.coeff k : ℚ)
      push_cast; rw [mul_div_cancel₀ _ hch_ne]
    · have hdeg_lt : G.natDegree < k := by rw [hG_deg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]; simp
  have hFloc_dvd : ∀ x : ℤ, ((p : pLocalSubring p) ^ E) ∣ Floc.eval (x : pLocalSubring p) := by
    intro x
    have hev_eq : Floc.eval (x : pLocalSubring p) = (((p : ℤ) * G.eval x : ℤ) : pLocalSubring p) := by
      apply Subtype.ext
      change (pLocalSubring p).subtype (Floc.eval (x : pLocalSubring p)) = (((p : ℤ) * G.eval x : ℤ) : ℚ)
      rw [← Polynomial.eval_map_apply, hFloc_eq, Polynomial.eval_mul, Polynomial.eval_C]
      have hGx : (G.map (Int.castRingHom ℚ)).eval (x : ℚ) = ((G.eval x : ℤ) : ℚ) := by
        rw [Polynomial.eval_map]; simp
      rw [map_intCast, hGx]
      push_cast; rfl
    rw [hev_eq]
    have hGx_dvd : (p : ℤ) ^ E ∣ (p : ℤ) * G.eval x := by
      rw [hE_eq, pow_add, pow_one]
      dsimp only [G]
      rw [Polynomial.eval_mul]
      have hP₁x : (N.factorial : ℤ) ∣ P₁.eval x := by
        dsimp only [P₁]
        rw [Polynomial.eval_prod]
        simpa using factorial_dvd_prod_int_sub N x
      have hpV : (p : ℤ) ^ padicValNat p N.factorial ∣ (N.factorial : ℤ) := by
        have hnat : p ^ padicValNat p N.factorial ∣ N.factorial := by
          rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
        exact_mod_cast hnat
      exact mul_dvd_mul_left (p : ℤ) (dvd_mul_of_dvd_left (dvd_trans hpV hP₁x) _)
    obtain ⟨q, hq⟩ := hGx_dvd
    exact ⟨(q : pLocalSubring p), by rw [hq]; push_cast; rfl⟩
  let cInt : ℕ → ℤ := fun k =>
    if k = d then (p : ℤ) else Classical.choose (exists_int_sub_dvd_pow (cLoc k) E)
  have hcInt_d : cInt d = (p : ℤ) := by simp [cInt]
  have hcInt_approx : ∀ k : ℕ, ((p : pLocalSubring p) ^ E) ∣ (cLoc k - (cInt k : pLocalSubring p)) := by
    intro k
    by_cases hkd : k = d
    · subst hkd
      rw [hcLoc_d, hcInt_d]
      have hcast : (((p : ℤ) : pLocalSubring p)) = (p : pLocalSubring p) := by push_cast; rfl
      rw [hcast, sub_self]; exact dvd_zero _
    · simp only [cInt, ite_eq_right_iff.2 (fun h => absurd h hkd)]
      exact Classical.choose_spec (exists_int_sub_dvd_pow (cLoc k) E)
  refine ⟨cInt, ?_, by rw [hcInt_d, pow_one], fun x => ?_⟩
  · rw [hcInt_d]
    intro hdvd
    have hnat : p ^ 2 ∣ p := by exact_mod_cast hdvd
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos hnat
    nlinarith
  · apply intCast_dvd_pow_of_pLocalSubring (p := p)
    have hdiff : Floc.eval (x : pLocalSubring p) -
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cInt k * x ^ k : ℤ) : pLocalSubring p) =
        ∑ k ∈ Finset.range (d + 1),
          (((d.choose k : ℕ) : pLocalSubring p) * (x : pLocalSubring p) ^ k) *
            (cLoc k - (cInt k : pLocalSubring p)) := by
      dsimp only [Floc]
      change Polynomial.evalRingHom (x : pLocalSubring p) _ - _ = _
      rw [map_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      ring
    have hdiff_dvd : ((p : pLocalSubring p) ^ E) ∣
        Floc.eval (x : pLocalSubring p) -
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cInt k * x ^ k : ℤ) : pLocalSubring p) := by
      rw [hdiff]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hcInt_approx k) _
    have hres := dvd_sub (hFloc_dvd x) hdiff_dvd
    simpa only [sub_sub_cancel] using hres

/-! ### Section 5C: Concrete Non-Saturated Odd-`p` Certification at `(p = 3, d = 15, s = 1)` -/

private lemma padicValNat_3_fact_12 : padicValNat 3 (Nat.factorial 12) = 5 := by
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := 12) Nat.prime_three
  rw [Nat.padicValNat_def]
  have h12 : 12 - (Nat.digits 3 12).sum = 10 := by decide
  rw [h12] at hleg
  omega

/-- Concrete `L = 2, a = 1 < b = 2, t = 0` certification at `(p = 3, d = 15, s = 1)`:
instantiates `odd_sLevel_lower_L2_zero_tail` to certify `HasSLevelFixedDivisor 3 15 1 6`. -/
theorem odd_sLevel_3_15_one : HasSLevelFixedDivisor 3 15 1 6 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := odd_sLevel_lower_L2_zero_tail (p := 3) (a := 1) (b := 2) le_rfl (by omega) (by omega)
  have hd : 1 * 3 ^ 2 + 2 * 3 = 15 := by norm_num
  have hr : sLevelExcessRadix 3 15 1 = 4 := by decide
  have hE : sLevelPrecisionExp 3 15 1 = 6 := by
    unfold sLevelPrecisionExp
    rw [hr, show 3 * 4 = 12 by norm_num, padicValNat_3_fact_12]
  rw [hd, hE] at h
  exact h

/-- Complete concrete exactness at the non-saturated odd-`p` point `(p = 3, d = 15, s = 1)`:
`HasSLevelFixedDivisor 3 15 1 M ↔ M ≤ 6`.
Lower bound follows from `odd_sLevel_3_15_one`; sharp upper bound `¬ HasSLevelFixedDivisor 3 15 1 7`
is certified via an explicit 14-point shift-annihilator witness modulo `3 ^ 7 = 2187`. -/
theorem odd_sLevel_3_15_one_exact (M : ℕ) :
    HasSLevelFixedDivisor 3 15 1 M ↔ M ≤ 6 := by
  constructor
  · intro hM
    by_contra hgt
    push Not at hgt
    have h7 : HasSLevelFixedDivisor 3 15 1 7 := hasSLevelFixedDivisor_mono_M hgt hM
    rcases h7 with ⟨c, hnd, _, hdiv⟩
    let w : Fin 14 → ZMod 2187 :=
      ![1247, 490, 1920, 118, 176, 234, 75, 42, 9, 16, 20, 24, 2, 1]
    have hlow : ∀ k : Fin 15,
        (Nat.choose 15 k.1 : ZMod 2187) * ∑ i : Fin 14, w i * (i.1 : ZMod 2187) ^ k.1 = 0 := by
      decide
    have htop : ∑ i : Fin 14, w i * (i.1 : ZMod 2187) ^ 15 = (243 : ZMod 2187) := by
      decide
    have hzero_i : ∀ i : Fin 14,
        ∑ k ∈ Finset.range 16,
          (Nat.choose 15 k : ZMod 2187) * (c k : ZMod 2187) * (i.1 : ZMod 2187) ^ k = 0 := by
      intro i
      have hdvd_i : ((2187 : ℕ) : ℤ) ∣
          ∑ k ∈ Finset.range 16, (Nat.choose 15 k : ℤ) * c k * (i.1 : ℤ) ^ k := by
        simpa only [show ((2187 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) ^ 7 by norm_num] using hdiv (i.1 : ℤ)
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2187).2 hdvd_i
      push_cast at hcast
      exact hcast
    have hcomb : ∑ i : Fin 14, w i *
        ∑ k ∈ Finset.range 16,
          (Nat.choose 15 k : ZMod 2187) * (c k : ZMod 2187) * (i.1 : ZMod 2187) ^ k = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hzero_i i, mul_zero]
    have hswap : ∑ i : Fin 14, w i *
          ∑ k ∈ Finset.range 16,
            (Nat.choose 15 k : ZMod 2187) * (c k : ZMod 2187) * (i.1 : ZMod 2187) ^ k =
        ∑ k ∈ Finset.range 16,
          (c k : ZMod 2187) * ((Nat.choose 15 k : ZMod 2187) *
            ∑ i : Fin 14, w i * (i.1 : ZMod 2187) ^ k) := by
      have h1 : ∀ i : Fin 14,
          w i * ∑ k ∈ Finset.range 16,
              (Nat.choose 15 k : ZMod 2187) * (c k : ZMod 2187) * (i.1 : ZMod 2187) ^ k =
          ∑ k ∈ Finset.range 16,
            (c k : ZMod 2187) * ((Nat.choose 15 k : ZMod 2187) * (w i * (i.1 : ZMod 2187) ^ k)) := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
    rw [hswap, Finset.sum_range_succ] at hcomb
    have hlow_sum : ∑ k ∈ Finset.range 15,
        (c k : ZMod 2187) * ((Nat.choose 15 k : ZMod 2187) *
          ∑ i : Fin 14, w i * (i.1 : ZMod 2187) ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hlow ⟨k, Finset.mem_range.1 hk⟩, mul_zero]
    rw [hlow_sum, zero_add, Nat.choose_self, Nat.cast_one, one_mul, htop] at hcomb
    have hcast_eq : (((c 15 * 243 : ℤ) : ZMod 2187)) = 0 := by
      push_cast; exact hcomb
    have hdvd2187 : ((2187 : ℕ) : ℤ) ∣ c 15 * 243 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2187).1 hcast_eq
    have hdvd9 : (3 : ℤ) ^ 2 ∣ c 15 := by
      have hsplit : ((2187 : ℕ) : ℤ) = (3 : ℤ) ^ 2 * 243 := by norm_num
      rw [hsplit] at hdvd2187
      exact (mul_dvd_mul_iff_right (by norm_num : (243 : ℤ) ≠ 0)).1 hdvd2187
    exact hnd hdvd9
  · intro hM
    exact hasSLevelFixedDivisor_mono_M hM odd_sLevel_3_15_one

end MathDiscovery.PrimePowerShiftStaircase
