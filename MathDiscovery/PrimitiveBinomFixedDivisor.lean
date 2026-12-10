import MathDiscovery.FrobeniusShiftAnnihilator
import MathDiscovery.PrimePowerShiftPrecision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace MathDiscovery.PrimitiveBinomFixedDivisor

open scoped BigOperators
open Finset Polynomial
open MathDiscovery.FrobeniusShiftAnnihilator
open MathDiscovery.PrimePowerShiftPrecision

/-!
# Primitive Non-Monic Binomially Constrained Fixed Divisors, Integral Affine Linear-Power Lattice
# Exponent, and Exact Stirling–Binomial LCM

Formalizes Campaign 8 Flagship 1 (**`DISC-0033` / `CAND-0243`**), resolving the primitive
non-monic open problem from `MathDiscovery.PrimePowerShiftPrecision` (`DISC-0032`) uniformly for
**all primes `p` (with zero `p = 2` vs. odd-`p` case split)** and **all degrees `d : ℕ`**.

## Main Results

Let `nz_p(n) = nzDigits p n` denote the number of nonzero base-`p` digits of `n`, let
`P_p(d) = primitiveFixedDivisorExp p d = v_p(d!) + nz_p(d + 1) - 1` (at `p = 2`:
`P_2(d) = d - v_2(d + 1)`, proved in `primitiveFixedDivisorExp_two_eq`), let
`L(d) = stirlingBinomExcess d = ∏_{p ≤ d prime} p ^ (nz_p(d + 1) - 1)`, and let
`D_prim^*(d) = globalPrimBinomFixedDivisor d = d! * L(d) = ∏_{p ≤ d prime} p ^ P_p(d)`.

1. **Theorems A1 & A2 — Exact `p`-adic and Global Primitive Binomially Constrained Fixed Divisor**
   (`primBinomPoly_fixedDivisor_padic_exact`, `global_primBinomPoly_fixedDivisor_exact`):
   Among primitive binomially constrained integer polynomials
   `F_c(X) = ∑_{k=0}^d C(d, k) c_k X^k` (`gcd_{k ≤ d} |c_k| = 1`), the exact maximal `p`-adic
   fixed-divisor exponent is `P_p(d)`, and globally the exact fixed divisor `D_prim^*(d)` is
   achieved simultaneously across all primes (with zero CRT!) by the single exact-degree-`d`
   primitive extremal polynomial `F_d^*(X) = D_prim^*(d) * C(X, d)` with leading coefficient
   `primBinomExtremalCoeff d d = L(d) ≠ 0` (`primBinomExtremalCoeff_self`,
   `primBinomExtremalCoeff_self_ne_zero`), and satisfies strong divisibility maximality
   `D ∣ D_prim^*(d)` for every fixed divisor `D` of any primitive `F_c`.
2. **Theorem B — Integral Affine Linear-Power Lattice Exponent**
   (`linearPowerLattice_exponent_iff`):
   An integer `N : ℤ` annihilates the quotient lattice
   `ℤ[U, X]_d / span_ℤ{(U + a X)^d : a ∈ ℤ}` (i.e., `N * U^{d-j} X^j ∈ span_ℤ{(U + a X)^d}` for
   all `0 ≤ j ≤ d`) if and only if `D_prim^*(d) ∣ N`. Thus `D_prim^*(d)` is the exact exponent
   (largest Smith Normal Form invariant factor) of the affine shift-power quotient.
3. **Theorem C — Prime-Power Simultaneous All-Monomial Isolation Threshold**
   (`exists_all_monomial_isolation_zmod_pow_iff`,
   `exists_all_mvPolynomial_monomial_isolation_zmod_pow_iff`):
   Over `ZMod (p ^ m)`, every monomial `U^{d-j} X^j` (`0 ≤ j ≤ d`) admits a nonzero isolator from
   `span{(U + a X)^d}` if and only if `P_p(d) + 1 ≤ m`. At `j = d`, `IsMonomialIsolator d d`
   coincides identically with `IsShiftAnnihilator d` from `DISC-0029`
   (`isMonomialIsolator_self_iff_isShiftAnnihilator`).
4. **Theorems D1 & D2 — Exact Stirling–Binomial `p`-adic Valuation Gap & LCM Companion to Farhi**
   (`stirling_binom_valuation_gap_exact`, `stirling_binom_lcm_eq`, together with their direct
   Mathlib `Nat.stirlingFirst` forms `nat_stirlingFirst_binom_valuation_gap_exact`,
   `nat_stirlingFirst_binom_lcm_eq` via `unsignedStirlingFirst_eq_nat_stirlingFirst`):
   For every prime `p` and `d : ℕ`, whenever `|s(d, k)| ≠ 0` (`k ≤ d`),
   `v_p(C(d, k)) - v_p(|s(d, k)|) ≤ nz_p(d + 1) - 1`, with exact equality attained at
   `k = witnessK p d` where `v_p(|s(d, k)|) = 0` and `v_p(C(d, k)) = nz_p(d + 1) - 1`; globally,
   `lcm_{0 ≤ k ≤ d} C(d, k) / gcd(C(d, k), |s(d, k)|) = L(d)`, dividing both Farhi LCMs
   (`stirlingBinomExcess_dvd_lcm_choose`, `stirlingBinomExcess_dvd_farhi_lcm`).
5. **Theorems E1 & E2 — Sharp Asymmetric Monic–Pólya–Primitive Sandwich & Global Separation**
   (`monic_polya_primitive_sandwich`, `shiftPrecisionExp_eq_padicValNat_factorial_iff`,
   `nzDigits_succ_eq_one_iff_exists_mul_pow`, `monic_polya_primitive_strict_of_ge_two`):
   For every prime `p` and `d : ℕ`, `E_p(d) ≤ v_p(d!) ≤ P_p(d)` and
   `D_monic^*(d) ∣ d! ∣ D_prim^*(d)`. Left collapse (`E_p(d) = v_p(d!)`), right collapse
   (`v_p(d!) = P_p(d)`), and full collapse (`E_p(d) = P_p(d)`) are all equivalent to
   `nz_p(d + 1) = 1` (i.e., `d + 1 = c * p ^ k` with `1 ≤ c < p`). Globally, strict separation
   `D_monic^*(d) < d! < D_prim^*(d)` holds for every `d ≥ 2`.
6. **Bonus Theorem F — Exact `ZMod p` Characterization for `j`-Pinned Fixed Divisors**
   (`jPinned_fixedDivisor_eq_zero_iff`, `exists_monomialIsolator_zmod_prime_iff`):
   Complete `m = 1` classification for all `0 ≤ j ≤ d`, generalizing Donahue's `thm:T1` (`j = d`).
7. **Kernel-Checked Concrete Certifications** (Section 9):
   Exact evaluations for `d = 0..6` of `stirlingBinomExcess`, `globalPrimBinomFixedDivisor`,
   `primitiveFixedDivisorExp` (`p = 2, 3, 5`), and strict Farhi separation `L(4) = 6 < 12`.

## Affine Shift Lattice vs. Full Projective Binary-Form Lattice

Theorem B (`linearPowerLattice_exponent_iff`) specifically governs the **affine shift lattice**
`L_aff(d) = span_ℤ{(U + a X)^d : a ∈ ℤ} ⊆ ℤ[U, X]_d`, where the coefficient of `U` is fixed to `1`.
This is **strictly smaller** than the **full projective binary-form / Veronese lattice**
`L_proj(d) = span_ℤ{(b U + a X)^d : a, b ∈ ℤ}` (studied in `DISC-0035` / Schinzel 2014), which
additionally contains `X^d = (0 · U + 1 · X)^d`. Already at `d = 2`:
- `ℤ[U, X]_2 / L_aff(2) ≅ ℤ/4ℤ` has exact exponent `D_prim^*(2) = 4`, whereas
- `ℤ[U, X]_2 / L_proj(2) ≅ ℤ/2ℤ` has exact exponent `2 ≠ 4`.
Prose and downstream applications must preserve this distinction strictly.

## Prior Art & Literature Attribution

Independent literature and OEIS auditing (`reviews/REVIEW-DISC-0033.md`) situates this module
relative to classical and modern work across five domains:

- **Higher-Order Bernoulli Numbers & Stirling–Binomial Valuations (Carlitz–Nörlund–Adelberg):**
  - **N. E. Nörlund (1924)**, *Vorlesungen über Differenzenrechnung*, Springer;
  - **L. Carlitz (1949)**, *Some properties of the Nörlund polynomials*, Duke Math. J. 16;
    **(1952)**, *Note on irreducibility of the Bernoulli and Euler polynomials*, Pacific J. Math. 2;
    **(1956)**, *The coefficients of `sinh x / sin x`*, Scripta Math. 22;
    **(1960)**, *A note on Bernoulli and Euler polynomials of the second kind*, Proc. AMS 11;
  - **A. Adelberg (1992)**, Acta Arith. 62; **(1995, 1999)**, Discrete Math. 139, 204;
    **(1996, 2000)**, J. Number Theory 59, 80; **(2018)**, *`p`-adic valuations of Stirling numbers
    via higher-order Bernoulli polynomials*, Int. J. Number Theory (`arXiv:1805.00995`).
  Through the exact Appell/Nörlund identity
  `s(d, k) / choose(d, k) = B_{d - k}^{(d + 1)}(1)` (and
  `s(d + 1, k + 1) / choose(d, k) = B_{d - k}^{(d + 1)}`), Theorem D connects directly to Carlitz's
  classical denominator bound `p ^ nz_p(ℓ) * B_m^{(ℓ)} ∈ ℤ_p` valid for all `m ≥ 0`. Whereas for
  `m ≥ ℓ` the `p`-adic pole genuinely reaches `nz_p(ℓ)` (e.g., `v_2(B_3^{(3)}) = -2 = -nz_2(3)`),
  restricting to `0 ≤ m < ℓ` (`0 ≤ k ≤ d`, `ℓ = d + 1`) drops the sharp maximum pole by `1` to
  `nz_p(d + 1) - 1`, attained explicitly at `k^*(p, d)` with `p ∤ |s(d, k^*)|`. Moreover,
  Section 4 (`stirling_binom_mem_pLocalSubring`) establishes the stronger two-index integrality
  `p ^ P_p(d) * s(n, k) / (C(d, k) * n!) ∈ ℤ_(p)` simultaneously for all `0 ≤ n ≤ d`, driving the
  five-way equivalence in Theorems A–C.
- **Binomial LCMs & Laguerre Denominators:**
  - **B. Farhi (2009)**, *An identity involving the least common multiple of binomial coefficients
    and its application*, Amer. Math. Monthly 116(9):836–839: establishes
    `lcm_{0 ≤ k ≤ d} C(d, k) = lcm(1, …, d + 1) / (d + 1)` (with `p`-adic valuation
    `⌊log_p(d + 1)⌋ - v_p(d + 1)`) and `lcm_{1 ≤ k ≤ d} k * C(d, k) = lcm(1, …, d)`. Our
    Stirling-weighted companion `L(d)` has `v_p(L(d)) = nz_p(d + 1) - 1`, strictly dividing
    Farhi's LCMs whenever `d + 1` has an internal zero base-`p` digit (e.g.,
    `L(4) = 6 < 12 = lcm_{k ≤ 4} C(4, k) = lcm_{1 ≤ k ≤ 4} k * C(4, k)`, `L(8) = 70 < 280`).
  - **P. Luschny**, `PowLaguerre` `RowLcm` (`d! * lcm_{k ≤ d} C(d, k) = 1, 1, 4, 18, 288, 1200,
    43200, 529200, 11289600, …`): diverges from `D_prim^*(d) = 1, 1, 4, 18, 144, 1200, 43200,
    529200, 2822400, …` already at `d = 4` (`288 ≠ 144`) and `d = 8` (`11289600 ≠ 2822400`).
- **Fixed Divisors, Stirling Valuations, Waring-Type Spans, & Catalytic Powering:**
  - **G. Pólya (1915)**, **A. Ostrowski (1919)**, **P.-J. Cahen & J.-L. Chabert (1997)**,
    **M. Bhargava (1997–2000)**, **A. Schinzel (2014)**, **S. Prasad, K. Rajkumar & A. Reddy (2019)**;
  - **T. Lengyel (2015)**, **P. Leonetti & C. Sanna (2017)**;
  - **J.-R. Joly (1970)**, **D. J. Newman & M. Slater (1979)**, **L. N. Vaserstein (1987)**;
  - **A. S. Donahue (2026)** (`thm:T1`), **MathDiscovery `DISC-0029`**
    (`MathDiscovery.FrobeniusShiftAnnihilator`), and **`DISC-0032`**
    (`MathDiscovery.PrimePowerShiftPrecision`).
- **OEIS Confirmation:** Independently verified absent from OEIS for all five core invariants:
  `P_2(d)`, `P_3(d)`, `P_5(d)`, `L(d)`, and `D_prim^*(d)`.

## Calibrated Novelty (`MASTERPLAN.md §12`, `N4` Strictly Withheld)

- **Overall (`DISC-0033` / `CAND-0243`):** **`N3`** (apparently novel substantive mathematical
  result; `N4` strictly withheld pending external human specialist review).
- **Theorems A1 & A2** (`primBinomPoly_fixedDivisor_padic_exact`,
  `global_primBinomPoly_fixedDivisor_exact`): **`N3`**.
- **Theorem B** (`linearPowerLattice_exponent_iff`): **`N3`**.
- **Theorem C** (`exists_all_monomial_isolation_zmod_pow_iff`,
  `exists_all_mvPolynomial_monomial_isolation_zmod_pow_iff`): **`N3`**.
- **Theorems D1 & D2** (`stirling_binom_valuation_gap_exact`, `stirling_binom_lcm_eq`,
  `nat_stirlingFirst_binom_valuation_gap_exact`, `nat_stirlingFirst_binom_lcm_eq`): **`N2–N3`**
  (upper bound closely adjacent to Carlitz 1949–1960 & Adelberg 1992–2018 on `B_m^{(ℓ)}` via
  `s(d, k) / C(d, k) = B_{d - k}^{(d + 1)}(1)`; sharp `m < ℓ` drop-by-1 characterization and
  uncataloged Farhi-companion LCM `L(d)` are new).
- **Theorems E1 & E2** (`monic_polya_primitive_sandwich`,
  `shiftPrecisionExp_eq_padicValNat_factorial_iff`, `monic_polya_primitive_strict_of_ge_two`):
  **`N3`**.
- **Bonus Theorem F** (`jPinned_fixedDivisor_eq_zero_iff`,
  `exists_monomialIsolator_zmod_prime_iff`): **`N2`** (complete `0 ≤ j ≤ d` generalization of
  Donahue's `thm:T1`).
-/

/-! ## Section 1: Core Definitions, Base-`p` `d` vs `d + 1` Digit Structure, & Product Identities -/

/-- Number of nonzero base-`p` digits of `n`. -/
def nzDigits (p n : ℕ) : ℕ :=
  ((Nat.digits p n).filter (· ≠ 0)).length

/-- Exact `p`-adic extremal fixed-divisor exponent for primitive binomially constrained degree-`d`
polynomials: `P_p(d) = v_p(d!) + nz_p(d + 1) - 1`. -/
def primitiveFixedDivisorExp (p d : ℕ) : ℕ :=
  padicValNat p (Nat.factorial d) + nzDigits p (d + 1) - 1

/-- Exact Stirling–binomial excess factor `L(d) = ∏_{p ≤ d prime} p ^ (nz_p(d + 1) - 1)`. -/
def stirlingBinomExcess (d : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (d + 1)).filter Nat.Prime, p ^ (nzDigits p (d + 1) - 1)

/-- Exact global extremal fixed divisor `D_prim^*(d) = d! * L(d)`. -/
def globalPrimBinomFixedDivisor (d : ℕ) : ℕ :=
  Nat.factorial d * stirlingBinomExcess d

/-- `nzDigits p n` equals the cardinality of `digitPositions p n`. -/
lemma nzDigits_eq_card_digitPositions (p n : ℕ) :
    nzDigits p n = (digitPositions p n).card := by
  unfold nzDigits digitPositions
  have h : ∀ L : List ℕ,
      (L.filter (· ≠ 0)).length =
        ((Finset.range L.length).filter (fun i => L.getD i 0 ≠ 0)).card := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      have hcard :
          ((Finset.range (t.length + 1)).filter (fun i => (a :: t).getD i 0 ≠ 0)).card =
            (if a ≠ 0 then 1 else 0) +
              ((Finset.range t.length).filter (fun i => t.getD i 0 ≠ 0)).card := by
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
      rw [hcard, ← ih]
      by_cases ha : a = 0
      · simp [ha]
      · simp [ha, add_comm]
  exact h (Nat.digits p n)

/-- Every positive integer has at least one nonzero digit in any base `p ≥ 2`. -/
lemma nzDigits_pos_of_pos {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) : 1 ≤ nzDigits p n := by
  unfold nzDigits
  have hne : Nat.digits p n ≠ [] := by
    rw [Nat.digits_def' (by omega) hn]
    simp
  have hlast : (Nat.digits p n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero p (Nat.ne_of_gt hn)
  have hmem : (Nat.digits p n).getLast hne ∈ (Nat.digits p n).filter (· ≠ 0) :=
    List.mem_filter.2 ⟨List.getLast_mem hne, by simpa using hlast⟩
  exact List.length_pos_of_mem hmem

lemma nzDigits_succ_pos {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : 1 ≤ nzDigits p (d + 1) :=
  nzDigits_pos_of_pos hp (Nat.succ_pos d)

lemma mem_digitPositions_iff {p : ℕ} (hp : 2 ≤ p) (n i : ℕ) :
    i ∈ digitPositions p n ↔ n / p ^ i % p ≠ 0 := by
  unfold digitPositions
  rw [Finset.mem_filter, Finset.mem_range, digits_getD_eq_div_mod hp]
  constructor
  · exact fun h => h.2
  · intro hne
    refine ⟨?_, hne⟩
    by_contra hge
    push Not at hge
    have h0 := div_pow_eq_zero_of_digits_length_le hp n i hge
    exact hne (by simp [h0])

/-- Exact base-`p` digit correspondence between `d` and `d + 1` around `t = padicValNat p (d + 1)`. -/
lemma digits_succ_structure {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    let t := padicValNat p (d + 1)
    (∀ i < t, d / p ^ i % p = p - 1 ∧ (d + 1) / p ^ i % p = 0) ∧
    (d / p ^ t % p + 1 = (d + 1) / p ^ t % p ∧ 1 ≤ (d + 1) / p ^ t % p) ∧
    (∀ i, t < i → (d + 1) / p ^ i % p = d / p ^ i % p) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  set t := padicValNat p (d + 1)
  have ht_eq : t = multiplicity p (d + 1) := Nat.padicValNat_def
  have hpt_dvd : p ^ t ∣ d + 1 := by
    rw [ht_eq]
    exact pow_multiplicity_dvd p (d + 1)
  obtain ⟨m, hm⟩ := hpt_dvd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', mul_zero] at hm
    omega
  have hm_ndvd : ¬ p ∣ m := by
    intro hpm
    have hpow1 : p ^ (t + 1) ∣ d + 1 := by
      rw [hm, pow_succ]
      exact mul_dvd_mul_left (p ^ t) hpm
    have hfin : FiniteMultiplicity p (d + 1) :=
      Nat.finiteMultiplicity_iff.2 ⟨hp.out.ne_one, Nat.succ_pos d⟩
    have hle : t + 1 ≤ multiplicity p (d + 1) := hfin.le_multiplicity_of_pow_dvd hpow1
    omega
  have hm_mod_pos : 1 ≤ m % p := by
    have : m % p ≠ 0 := fun h0 => hm_ndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hm_mod_lt : m % p < p := Nat.mod_lt m hp_pos
  have hpt_pos : 0 < p ^ t := Nat.pow_pos hp_pos
  have hd_eq : d = p ^ t * (m - 1) + (p ^ t - 1) := by
    have h1 : p ^ t * m = p ^ t * (m - 1) + p ^ t := by
      calc p ^ t * m = p ^ t * (m - 1 + 1) := by rw [Nat.sub_add_cancel hm_pos]
        _ = p ^ t * (m - 1) + p ^ t := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hpi_pos : 0 < p ^ i := Nat.pow_pos hp_pos
    have hsplit : p ^ t = p ^ i * p ^ (t - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    have hp_dvd_rem : p ∣ p ^ (t - i) := dvd_pow_self p (by omega)
    have hdiv_succ : (d + 1) / p ^ i = p ^ (t - i) * m := by
      rw [hm, hsplit, mul_assoc, Nat.mul_div_cancel_left _ hpi_pos]
    have hmod_succ : (d + 1) / p ^ i % p = 0 := by
      rw [hdiv_succ]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp_dvd_rem m)
    have hdiv_d : d / p ^ i = p ^ (t - i) * (m - 1) + (p ^ (t - i) - 1) := by
      have hsub : p ^ t - 1 = p ^ i * (p ^ (t - i) - 1) + (p ^ i - 1) := by
        have h1 : 1 ≤ p ^ (t - i) := Nat.one_le_pow _ _ hp_pos
        have h2 : p ^ i * p ^ (t - i) = p ^ i * (p ^ (t - i) - 1) + p ^ i := by
          calc p ^ i * p ^ (t - i) = p ^ i * (p ^ (t - i) - 1 + 1) := by rw [Nat.sub_add_cancel h1]
            _ = p ^ i * (p ^ (t - i) - 1) + p ^ i := by ring
        omega
      rw [hd_eq, hsub, hsplit]
      have hrw : p ^ i * p ^ (t - i) * (m - 1) + (p ^ i * (p ^ (t - i) - 1) + (p ^ i - 1)) =
          p ^ i * (p ^ (t - i) * (m - 1) + (p ^ (t - i) - 1)) + (p ^ i - 1) := by ring
      rw [hrw, Nat.mul_add_div hpi_pos, Nat.div_eq_of_lt (by omega : p ^ i - 1 < p ^ i), add_zero]
    have hmod_d : d / p ^ i % p = p - 1 := by
      rw [hdiv_d]
      obtain ⟨q, hq⟩ := hp_dvd_rem
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq0' : q = 0 := by omega
        rw [hq0', mul_zero] at hq
        have : 0 < p ^ (t - i) := Nat.pow_pos hp_pos
        omega
      have hrw : p ^ (t - i) * (m - 1) + (p ^ (t - i) - 1) =
          p * (q * (m - 1) + (q - 1)) + (p - 1) := by
        rw [hq]
        have hpq_pos : 1 ≤ p * q := by nlinarith
        zify [hpq_pos, hq_pos, hp_pos]
        ring
      rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    exact ⟨hmod_d, hmod_succ⟩
  · have hdiv_succ : (d + 1) / p ^ t = m := by
      rw [hm, Nat.mul_div_cancel_left _ hpt_pos]
    have hdiv_d : d / p ^ t = m - 1 := by
      rw [hd_eq, Nat.mul_add_div hpt_pos, Nat.div_eq_of_lt (by omega : p ^ t - 1 < p ^ t), add_zero]
    rw [hdiv_succ, hdiv_d]
    have hmod_sub : (m - 1) % p + 1 = m % p := by
      have hdivm : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
      have hrw : m - 1 = p * (m / p) + (m % p - 1) := by omega
      rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m % p - 1 < p)]
      omega
    exact ⟨hmod_sub, hm_mod_pos⟩
  · intro i hi
    have hpi_eq : p ^ i = p ^ t * p ^ (i - t) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    have hdiv_succ : (d + 1) / p ^ i = m / p ^ (i - t) := by
      rw [hpi_eq, ← Nat.div_div_eq_div_mul, hm, Nat.mul_div_cancel_left _ hpt_pos]
    have hdiv_d : d / p ^ i = (m - 1) / p ^ (i - t) := by
      rw [hpi_eq, ← Nat.div_div_eq_div_mul, hd_eq, Nat.mul_add_div hpt_pos,
        Nat.div_eq_of_lt (by omega : p ^ t - 1 < p ^ t), add_zero]
    rw [hdiv_succ, hdiv_d]
    have hdiv_eq : (m - 1) / p ^ (i - t) = m / p ^ (i - t) := by
      have hp_dvd : p ∣ p ^ (i - t) := dvd_pow_self p (by omega)
      have hmod_ne : m % p ^ (i - t) ≠ 0 := by
        intro h0
        exact hm_ndvd (dvd_trans hp_dvd (Nat.dvd_of_mod_eq_zero h0))
      have hmod_pos : 1 ≤ m % p ^ (i - t) := Nat.pos_of_ne_zero hmod_ne
      have hdm : m = p ^ (i - t) * (m / p ^ (i - t)) + m % p ^ (i - t) :=
        (Nat.div_add_mod m (p ^ (i - t))).symm
      have hlt : m % p ^ (i - t) - 1 < p ^ (i - t) := by
        have := Nat.mod_lt m (Nat.pow_pos hp_pos (n := i - t))
        omega
      have hrw : m - 1 = p ^ (i - t) * (m / p ^ (i - t)) + (m % p ^ (i - t) - 1) := by
        have := hdm
        omega
      rw [hrw, Nat.mul_add_div (Nat.pow_pos hp_pos), Nat.div_eq_of_lt hlt, add_zero]
    rw [hdiv_eq]

/-- The nonzero base-`p` digit positions of `d + 1` equal `{t} ⊔ {i > t : d_i > 0}` where
`t = padicValNat p (d + 1)`. -/
lemma digitPositions_succ_eq {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    digitPositions p (d + 1) =
      insert (padicValNat p (d + 1))
        ((digitPositions p d).filter (fun i => padicValNat p (d + 1) < i)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set t := padicValNat p (d + 1)
  obtain ⟨h_lt, h_eq, h_gt⟩ := digits_succ_structure (p := p) d
  ext i
  simp only [Finset.mem_insert, Finset.mem_filter, mem_digitPositions_iff hp2]
  rcases lt_trichotomy i t with hlt | rfl | hgt
  · have h0 := (h_lt i hlt).2
    constructor
    · intro hne; exact absurd h0 hne
    · rintro (rfl | ⟨_, hgt'⟩) <;> omega
  · constructor
    · intro _; exact Or.inl rfl
    · intro _
      have hge1 : 1 ≤ (d + 1) / p ^ t % p := h_eq.2
      omega
  · rw [h_gt i hgt]
    constructor
    · intro hne; exact Or.inr ⟨hne, hgt⟩
    · rintro (rfl | ⟨hne, _⟩)
      · omega
      · exact hne

lemma nzDigits_succ_sub_one_eq {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    nzDigits p (d + 1) - 1 =
      ((digitPositions p d).filter (fun i => padicValNat p (d + 1) < i)).card := by
  rw [nzDigits_eq_card_digitPositions, digitPositions_succ_eq, Finset.card_insert_of_notMem]
  · omega
  · simp

/-- Exact base-`p` digit-sum identity linking `d` and `d + 1`:
`digitSum p d + 1 = digitSum p (d + 1) + (p - 1) * padicValNat p (d + 1)`. -/
lemma digitSum_add_one_eq_succ {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    digitSum p d + 1 = digitSum p (d + 1) + (p - 1) * padicValNat p (d + 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set t := padicValNat p (d + 1)
  obtain ⟨h_lt, h_eq, h_gt⟩ := digits_succ_structure (p := p) d
  set M := max (max (Nat.digits p d).length (Nat.digits p (d + 1)).length) (t + 1)
  have hsum_d : digitSum p d = ∑ i ∈ Finset.range M, d / p ^ i % p := by
    rw [digitSum_eq_sum_range]
    have hcongr : ∑ m ∈ Finset.range (Nat.digits p d).length, (Nat.digits p d).getD m 0 =
        ∑ m ∈ Finset.range (Nat.digits p d).length, d / p ^ m % p :=
      Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 d m
    rw [hcongr]
    have hle : (Nat.digits p d).length ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    refine Finset.sum_subset (Finset.range_mono hle) fun i _ hi => ?_
    rw [Finset.mem_range] at hi
    push Not at hi
    rw [div_pow_eq_zero_of_digits_length_le hp2 d i hi, Nat.zero_mod]
  have hsum_succ : digitSum p (d + 1) = ∑ i ∈ Finset.range M, (d + 1) / p ^ i % p := by
    rw [digitSum_eq_sum_range]
    have hcongr : ∑ m ∈ Finset.range (Nat.digits p (d + 1)).length, (Nat.digits p (d + 1)).getD m 0 =
        ∑ m ∈ Finset.range (Nat.digits p (d + 1)).length, (d + 1) / p ^ m % p :=
      Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 (d + 1) m
    rw [hcongr]
    have hle : (Nat.digits p (d + 1)).length ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    refine Finset.sum_subset (Finset.range_mono hle) fun i _ hi => ?_
    rw [Finset.mem_range] at hi
    push Not at hi
    rw [div_pow_eq_zero_of_digits_length_le hp2 (d + 1) i hi, Nat.zero_mod]
  have hM : t + 1 ≤ M := le_max_right _ _
  have hsplit : ∀ f : ℕ → ℕ,
      ∑ i ∈ Finset.range M, f i =
        (∑ i ∈ Finset.range t, f i) + f t + ∑ i ∈ Finset.Ico (t + 1) M, f i := by
    intro f
    have h1 : Finset.range M = Finset.range (t + 1) ∪ Finset.Ico (t + 1) M := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  rw [hsum_d, hsum_succ, hsplit (fun i => d / p ^ i % p), hsplit (fun i => (d + 1) / p ^ i % p)]
  have hlow_d : ∑ i ∈ Finset.range t, d / p ^ i % p = t * (p - 1) := by
    rw [Finset.sum_congr rfl (fun i hi => (h_lt i (Finset.mem_range.1 hi)).1)]
    simp [t]
  have hlow_succ : ∑ i ∈ Finset.range t, (d + 1) / p ^ i % p = 0 :=
    Finset.sum_eq_zero fun i hi => (h_lt i (Finset.mem_range.1 hi)).2
  have hhigh : ∑ i ∈ Finset.Ico (t + 1) M, (d + 1) / p ^ i % p =
      ∑ i ∈ Finset.Ico (t + 1) M, d / p ^ i % p :=
    Finset.sum_congr rfl fun i hi => h_gt i (by rw [Finset.mem_Ico] at hi; omega)
  rw [hlow_d, hlow_succ, hhigh, zero_add]
  have hteq : d / p ^ t % p + 1 = (d + 1) / p ^ t % p := h_eq.1
  have hmul : t * (p - 1) = (p - 1) * t := mul_comm _ _
  omega

/-- For `p = 2`, `nzDigits 2 n = digitSum 2 n`. -/
lemma nzDigits_two_eq_digitSum (n : ℕ) : nzDigits 2 n = digitSum 2 n := by
  rw [nzDigits_eq_card_digitPositions, digitSum_eq_sum_range, digitPositions]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt := digits_getD_lt_base (b := 2) (by omega) n i
  split_ifs with hne <;> omega

/-- Legendre's formula in `padicValNat` form:
`(p - 1) * padicValNat p d.factorial = d - digitSum p d`. -/
lemma sub_one_mul_padicValNat_factorial_eq {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    (p - 1) * padicValNat p d.factorial = d - digitSum p d := by
  rw [Nat.padicValNat_def]
  simpa [digitSum] using Nat.Prime.sub_one_mul_multiplicity_factorial (n := d) hp.out

/-- **Closed form at `p = 2`**: `primitiveFixedDivisorExp 2 d = d - padicValNat 2 (d + 1)`. -/
theorem primitiveFixedDivisorExp_two_eq (d : ℕ) :
    primitiveFixedDivisorExp 2 d = d - padicValNat 2 (d + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold primitiveFixedDivisorExp
  have hleg := sub_one_mul_padicValNat_factorial_eq (p := 2) d
  have hds := digitSum_add_one_eq_succ (p := 2) d
  have hnz := nzDigits_two_eq_digitSum (d + 1)
  have hds_le : digitSum 2 d ≤ d := by
    have h1 := eq_sum_digits_pow (b := 2) d
    rw [digitSum_eq_sum_range]
    calc ∑ m ∈ Finset.range (Nat.digits 2 d).length, (Nat.digits 2 d).getD m 0
        ≤ ∑ m ∈ Finset.range (Nat.digits 2 d).length, (Nat.digits 2 d).getD m 0 * 2 ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      _ = d := h1.symm
  omega

/-- For any prime `p > d`, `nzDigits p (d + 1) = 1`. -/
lemma nzDigits_succ_eq_one_of_lt {p d : ℕ} [hp : Fact p.Prime] (h : d < p) :
    nzDigits p (d + 1) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hlt : d + 1 < p
  · unfold nzDigits
    rw [Nat.digits_of_lt p (d + 1) (by omega) hlt]
    simp
  · have heq : d + 1 = p := by omega
    rw [heq]
    unfold nzDigits
    have hdig : Nat.digits p p = [0, 1] := by
      rw [Nat.digits_def' (by omega) hp.out.pos, Nat.mod_self, Nat.div_self hp.out.pos,
        Nat.digits_of_lt p 1 (by omega) (by omega)]
    rw [hdig]
    simp

/-- For any prime `p > d`, `primitiveFixedDivisorExp p d = 0`. -/
lemma primitiveFixedDivisorExp_eq_zero_of_lt {p d : ℕ} [hp : Fact p.Prime] (h : d < p) :
    primitiveFixedDivisorExp p d = 0 := by
  unfold primitiveFixedDivisorExp
  have hnz : nzDigits p (d + 1) = 1 := nzDigits_succ_eq_one_of_lt h
  have hfac : padicValNat p d.factorial = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (fun hdvd => by
      have := (Nat.Prime.dvd_factorial hp.out).1 hdvd
      omega)
  rw [hnz, hfac]

lemma stirlingBinomExcess_pos (d : ℕ) : 0 < stirlingBinomExcess d := by
  unfold stirlingBinomExcess
  exact Finset.prod_pos fun p hp => Nat.pow_pos (Finset.mem_filter.1 hp).2.pos

lemma globalPrimBinomFixedDivisor_pos (d : ℕ) : 0 < globalPrimBinomFixedDivisor d :=
  Nat.mul_pos (Nat.factorial_pos d) (stirlingBinomExcess_pos d)

/-- Prime factorization product formula for `d!`. -/
lemma factorial_eq_prod_prime_pow (d : ℕ) :
    Nat.factorial d =
      ∏ p ∈ (Finset.range (d + 1)).filter Nat.Prime, p ^ padicValNat p (Nat.factorial d) := by
  have hne : Nat.factorial d ≠ 0 := Nat.factorial_ne_zero d
  have hsupp : (Nat.factorial d).primeFactors = (Finset.range (d + 1)).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨Nat.lt_succ_of_le (hp.dvd_factorial.1 hdvd), hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨hp, hp.dvd_factorial.2 (Nat.lt_succ_iff.1 hlt), hne⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hne
  rw [hsupp] at hprod
  conv_lhs => rw [hprod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := (Finset.mem_filter.1 hp).2
  rw [Nat.factorization_def _ hp', Nat.padicValNat_def]

/-- **Product Form of `globalPrimBinomFixedDivisor`**:
`globalPrimBinomFixedDivisor d = ∏ p ≤ d prime, p ^ primitiveFixedDivisorExp p d`. -/
theorem globalPrimBinomFixedDivisor_eq_prod (d : ℕ) :
    globalPrimBinomFixedDivisor d =
      ∏ p ∈ (Finset.range (d + 1)).filter Nat.Prime, p ^ primitiveFixedDivisorExp p d := by
  unfold globalPrimBinomFixedDivisor stirlingBinomExcess
  rw [factorial_eq_prod_prime_pow d, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := (Finset.mem_filter.1 hp).2
  have hnz : 1 ≤ nzDigits p (d + 1) := nzDigits_succ_pos hp'.two_le d
  rw [← pow_add]
  congr 1
  unfold primitiveFixedDivisorExp
  omega

/-- Helper: `padicValNat p` of a product of prime powers over a set of primes. -/
lemma padicValNat_prod_prime_pow {p : ℕ} [hp : Fact p.Prime] (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) :
    padicValNat p (∏ q ∈ S, q ^ e q) = if p ∈ S then e p else 0 := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp.out,
    Nat.factorization_prod (fun q hq => pow_ne_zero _ (hS q hq).ne_zero)]
  have hsum_apply : ∀ (T : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ x ∈ T, f x) p = ∑ x ∈ T, f x p := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  have hterm : ∀ q ∈ S, ((q ^ e q).factorization) p = if q = p then e q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q hq).factorization]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hqp), hqp]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq']

lemma padicValNat_stirlingBinomExcess {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    padicValNat p (stirlingBinomExcess d) = nzDigits p (d + 1) - 1 := by
  unfold stirlingBinomExcess
  rw [padicValNat_prod_prime_pow _ (fun q hq => (Finset.mem_filter.1 hq).2)]
  split_ifs with hmem
  · rfl
  · have hlt : d < p := by
      by_contra hle
      exact hmem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp.out⟩)
    rw [nzDigits_succ_eq_one_of_lt hlt]

lemma padicValNat_globalPrimBinomFixedDivisor {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    padicValNat p (globalPrimBinomFixedDivisor d) = primitiveFixedDivisorExp p d := by
  rw [globalPrimBinomFixedDivisor_eq_prod]
  rw [padicValNat_prod_prime_pow _ (fun q hq => (Finset.mem_filter.1 hq).2)]
  split_ifs with hmem
  · rfl
  · have hlt : d < p := by
      by_contra hle
      exact hmem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp.out⟩)
    exact (primitiveFixedDivisorExp_eq_zero_of_lt hlt).symm

/-! ## Section 2: Stirling Numbers of the First Kind & Newton Forward-Difference Inversion -/

/-- Falling factorial polynomial `∏_{i < n} (X - i)` over `ℤ`. -/
noncomputable def fallingPoly (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ))

/-- Rising factorial polynomial `∏_{i < n} (X + i)` over `ℕ`. -/
noncomputable def risingPoly (n : ℕ) : Polynomial ℕ :=
  ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C i)

/-- Signed Stirling number of the first kind `s(n, k)`, defined as the coefficient of `X ^ k`
in `∏_{i < n} (X - i)`. -/
noncomputable def signedStirlingFirst (n k : ℕ) : ℤ :=
  (fallingPoly n).coeff k

/-- Unsigned Stirling number of the first kind `|s(n, k)|`, defined as the coefficient of `X ^ k`
in `∏_{i < n} (X + i)`. -/
noncomputable def unsignedStirlingFirst (n k : ℕ) : ℕ :=
  (risingPoly n).coeff k

lemma fallingPoly_natDegree_le (n : ℕ) : (fallingPoly n).natDegree ≤ n := by
  induction n with
  | zero => simp [fallingPoly]
  | succ n ih =>
    unfold fallingPoly at ih ⊢
    rw [Finset.prod_range_succ]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg : (Polynomial.X - Polynomial.C (n : ℤ)).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_X_sub_C (n : ℤ) |> le_of_eq
    omega

lemma risingPoly_natDegree_le (n : ℕ) : (risingPoly n).natDegree ≤ n := by
  induction n with
  | zero => simp [risingPoly]
  | succ n ih =>
    unfold risingPoly at ih ⊢
    rw [Finset.prod_range_succ]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg : (Polynomial.X + Polynomial.C n).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_X_add_C n |> le_of_eq
    omega

lemma signedStirlingFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    signedStirlingFirst n k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (fallingPoly_natDegree_le n) h)

lemma unsignedStirlingFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    unsignedStirlingFirst n k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (risingPoly_natDegree_le n) h)

lemma signedStirlingFirst_zero (k : ℕ) :
    signedStirlingFirst 0 k = if k = 0 then 1 else 0 := by
  simp [signedStirlingFirst, fallingPoly, Polynomial.coeff_one]

lemma unsignedStirlingFirst_zero (k : ℕ) :
    unsignedStirlingFirst 0 k = if k = 0 then 1 else 0 := by
  simp [unsignedStirlingFirst, risingPoly, Polynomial.coeff_one]

lemma signedStirlingFirst_succ_zero (n : ℕ) :
    signedStirlingFirst (n + 1) 0 = -(n : ℤ) * signedStirlingFirst n 0 := by
  unfold signedStirlingFirst fallingPoly
  rw [Finset.prod_range_succ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

lemma unsignedStirlingFirst_succ_zero (n : ℕ) :
    unsignedStirlingFirst (n + 1) 0 = n * unsignedStirlingFirst n 0 := by
  unfold unsignedStirlingFirst risingPoly
  rw [Finset.prod_range_succ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  ring

lemma signedStirlingFirst_succ_succ (n k : ℕ) :
    signedStirlingFirst (n + 1) (k + 1) =
      signedStirlingFirst n k - (n : ℤ) * signedStirlingFirst n (k + 1) := by
  simp only [signedStirlingFirst, fallingPoly, Finset.prod_range_succ, mul_sub,
    Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
  ring

lemma unsignedStirlingFirst_succ_succ (n k : ℕ) :
    unsignedStirlingFirst (n + 1) (k + 1) =
      unsignedStirlingFirst n k + n * unsignedStirlingFirst n (k + 1) := by
  simp only [unsignedStirlingFirst, risingPoly, Finset.prod_range_succ, mul_add,
    Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
  ring

/-- Sign relation between signed and unsigned Stirling numbers of the first kind. -/
theorem signedStirlingFirst_eq_neg_one_pow_mul_unsigned (n k : ℕ) :
    signedStirlingFirst n k = (-1 : ℤ) ^ (n - k) * (unsignedStirlingFirst n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    rw [signedStirlingFirst_zero, unsignedStirlingFirst_zero]
    split_ifs <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [signedStirlingFirst_succ_zero, unsignedStirlingFirst_succ_zero, ih 0]
      simp only [Nat.sub_zero, Nat.cast_mul, pow_succ]
      ring
    | succ k =>
      by_cases hkn : n < k
      · rw [signedStirlingFirst_eq_zero_of_lt (Nat.succ_lt_succ hkn),
          unsignedStirlingFirst_eq_zero_of_lt (Nat.succ_lt_succ hkn)]
        simp
      · rw [signedStirlingFirst_succ_succ, unsignedStirlingFirst_succ_succ, ih k, ih (k + 1)]
        push_cast
        by_cases hkeq : k = n
        · subst hkeq
          rw [unsignedStirlingFirst_eq_zero_of_lt (Nat.lt_succ_self k)]
          simp
        · have hlt : k < n := by omega
          have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
          rw [hsub2, pow_succ]
          ring

lemma signedStirlingFirst_natAbs (n k : ℕ) :
    (signedStirlingFirst n k).natAbs = unsignedStirlingFirst n k := by
  rw [signedStirlingFirst_eq_neg_one_pow_mul_unsigned, Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- Exact bridge between `unsignedStirlingFirst` and Mathlib's canonical `Nat.stirlingFirst`
(`Mathlib.Combinatorics.Enumerative.Stirling`). -/
theorem unsignedStirlingFirst_eq_nat_stirlingFirst (n k : ℕ) :
    unsignedStirlingFirst n k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [unsignedStirlingFirst_zero]
    | succ k => simp [unsignedStirlingFirst_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [unsignedStirlingFirst_succ_zero, ih 0]
      cases n with
      | zero => simp
      | succ m => simp
    | succ k =>
      rw [unsignedStirlingFirst_succ_succ, Nat.stirlingFirst_succ_succ, ih k, ih (k + 1), add_comm]

lemma signedStirlingFirst_self (n : ℕ) : signedStirlingFirst n n = 1 := by
  rw [signedStirlingFirst_eq_neg_one_pow_mul_unsigned, Nat.sub_self, pow_zero, one_mul,
    unsignedStirlingFirst_eq_nat_stirlingFirst, Nat.stirlingFirst_self, Nat.cast_one]

/-- The `n`-th forward difference of a polynomial `F ∈ ℚ[X]` at `0`. -/
noncomputable def fwdDiff (F : Polynomial ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * F.eval (j : ℚ)

/-- Falling factorial evaluation identity for `m, n : ℕ`:
`∏_{i < n} (m - i : ℚ) = if n ≤ m then (n.factorial : ℚ) * (m.choose n : ℚ) else 0`. -/
lemma prod_nat_sub_eq_factorial_mul_choose (m n : ℕ) :
    ∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ)) =
      if n ≤ m then (n.factorial : ℚ) * (m.choose n : ℚ) else 0 := by
  split_ifs with hnm
  · have hnat : ∀ r ≤ m, ∏ i ∈ Finset.range r, (m - i) = m.descFactorial r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih (by omega), mul_comm]
    have hcast : ∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ)) =
        ((∏ i ∈ Finset.range n, (m - i) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Nat.cast_sub (by omega)]
    rw [hcast, hnat n hnm, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · push Not at hnm
    exact Finset.prod_eq_zero (Finset.mem_range.2 hnm) (by ring)

/-- Binomial inversion identity: `∑_{n=0}^m C(m, n) Δ^n F(0) = F(m)`. -/
lemma sum_choose_mul_fwdDiff (F : Polynomial ℚ) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), (m.choose n : ℚ) * fwdDiff F n = F.eval (m : ℚ) := by
  unfold fwdDiff
  have hexp : ∑ n ∈ Finset.range (m + 1),
      (m.choose n : ℚ) * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * F.eval (j : ℚ) =
      ∑ n ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ n then (m.choose n : ℚ) * ((-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * F.eval (j : ℚ))
        else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [Finset.mul_sum]
    have hsub : Finset.range (n + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun j => j ≤ n) = Finset.range (n + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [hexp, Finset.sum_comm]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hnm
      rw [Finset.mem_range] at hn
      have hnot : ¬ m ≤ n := by omega
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hnot
  · intro j hj hjm
    rw [Finset.mem_range] at hj
    have hlt : j < m := by omega
    have hinner : ∑ n ∈ Finset.range (m + 1),
        (if j ≤ n then (m.choose n : ℚ) * ((-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * F.eval (j : ℚ))
         else 0) =
        ((m.choose j : ℚ) * F.eval (j : ℚ)) *
          ∑ r ∈ Finset.range (m - j + 1), ((m - j).choose r : ℚ) * (-1 : ℚ) ^ r := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n - j) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [Finset.mem_filter] at hn₁ hn₂
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨r + j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        have hch : m.choose n * n.choose j = m.choose j * (m - j).choose (n - j) := by
          have h1 := Nat.choose_mul (n := m) (k := n) (s := j) (by omega)
          simpa [Nat.sub_sub_self (by omega : j ≤ n)] using h1
        have hchQ : (m.choose n : ℚ) * (n.choose j : ℚ) =
            (m.choose j : ℚ) * ((m - j).choose (n - j) : ℚ) := by exact_mod_cast hch
        calc (m.choose n : ℚ) * ((-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * F.eval (j : ℚ))
            = ((m.choose n : ℚ) * (n.choose j : ℚ)) * ((-1 : ℚ) ^ (n - j) * F.eval (j : ℚ)) := by ring
          _ = ((m.choose j : ℚ) * ((m - j).choose (n - j) : ℚ)) *
                ((-1 : ℚ) ^ (n - j) * F.eval (j : ℚ)) := by rw [hchQ]
          _ = (m.choose j : ℚ) * F.eval (j : ℚ) *
                (((m - j).choose (n - j) : ℚ) * (-1 : ℚ) ^ (n - j)) := by ring
    rw [hinner]
    have hbin : ∑ r ∈ Finset.range (m - j + 1), ((m - j).choose r : ℚ) * (-1 : ℚ) ^ r = 0 := by
      have hpow := add_pow (-1 : ℚ) (1 : ℚ) (m - j)
      simp only [neg_add_cancel, zero_pow (by omega : m - j ≠ 0), one_pow, mul_one] at hpow
      calc ∑ r ∈ Finset.range (m - j + 1), ((m - j).choose r : ℚ) * (-1 : ℚ) ^ r
          = ∑ r ∈ Finset.range (m - j + 1), (-1 : ℚ) ^ r * ((m - j).choose r : ℚ) :=
            Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := hpow.symm
    rw [hbin, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hnot

/-- **Newton Forward-Difference Inversion** in `ℚ[X]`:
every polynomial `F` of degree `≤ d` equals `∑_{n=0}^d (Δ^n F(0) / n!) * ∏_{i < n} (X - i)`. -/
theorem newton_forward_difference_inversion {d : ℕ} (F : Polynomial ℚ) (hdeg : F.natDegree ≤ d) :
    F = ∑ n ∈ Finset.range (d + 1),
      Polynomial.C (fwdDiff F n / (n.factorial : ℚ)) *
        (fallingPoly n).map (Int.castRingHom ℚ) := by
  let G : Polynomial ℚ :=
    ∑ n ∈ Finset.range (d + 1),
      Polynomial.C (fwdDiff F n / (n.factorial : ℚ)) *
        (fallingPoly n).map (Int.castRingHom ℚ)
  have hG_deg : G.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun n hn => ?_⟩
    rw [Finset.mem_range] at hn
    change (Polynomial.C (fwdDiff F n / (n.factorial : ℚ)) *
      (fallingPoly n).map (Int.castRingHom ℚ)).natDegree ≤ d
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans Polynomial.natDegree_map_le ?_
    exact le_trans (fallingPoly_natDegree_le n) (by omega)
  have hmap_fall : ∀ n : ℕ,
      (fallingPoly n).map (Int.castRingHom ℚ) =
        ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℚ)) := by
    intro n
    unfold fallingPoly
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hev : ∀ m ∈ Finset.range (d + 1), (F - G).eval (m : ℚ) = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hGeval : G.eval (m : ℚ) = ∑ n ∈ Finset.range (m + 1), (m.choose n : ℚ) * fwdDiff F n := by
      dsimp only [G]
      change (Polynomial.evalRingHom (m : ℚ)) _ = _
      rw [map_sum]
      have hterm : ∀ n ∈ Finset.range (d + 1),
          (Polynomial.evalRingHom (m : ℚ)) (Polynomial.C (fwdDiff F n / (n.factorial : ℚ)) *
            (fallingPoly n).map (Int.castRingHom ℚ)) =
          if n ≤ m then (m.choose n : ℚ) * fwdDiff F n else 0 := by
        intro n _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          hmap_fall, Polynomial.eval_prod]
        have hpe : ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℚ)).eval (m : ℚ) =
            ∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ)) :=
          Finset.prod_congr rfl fun i _ => by simp
        rw [hpe, prod_nat_sub_eq_factorial_mul_choose]
        split_ifs with hnm
        · have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
          field_simp [hfac]
        · ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range (d + 1)).filter (fun n => n ≤ m) = Finset.range (m + 1) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [hGeval, sum_choose_mul_fwdDiff]
  by_contra hne
  have hsub_ne : F - G ≠ 0 := sub_ne_zero.2 hne
  have hsub_deg : (F - G).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le F G) (max_le hdeg hG_deg)
  let rootsFin : Finset ℚ := (Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)
  have hcard_roots : rootsFin.card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub_roots : rootsFin.val ≤ (F - G).roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ rootsFin
    · have h1 : Multiset.count a rootsFin.val = 1 :=
        Multiset.count_eq_one_of_mem rootsFin.nodup ha
      rw [h1]
      rcases Finset.mem_image.1 ha with ⟨m, hm, rfl⟩
      exact (Polynomial.count_roots (F - G)).symm ▸
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hsub_ne).2 (hev m hm))
    · have h0 : Multiset.count a rootsFin.val = 0 := Multiset.count_eq_zero.2 ha
      omega
  have hcard_le := Multiset.card_le_card hsub_roots
  have hcard_fg := Polynomial.card_roots' (F - G)
  change rootsFin.card ≤ (F - G).roots.card at hcard_le
  omega

/-- Coefficient form of Newton forward-difference inversion:
`F.coeff k = ∑_{n=0}^d (signedStirlingFirst n k / n!) * Δ^n F(0)`. -/
theorem coeff_eq_sum_signedStirlingFirst_mul_fwdDiff {d : ℕ} (F : Polynomial ℚ)
    (hdeg : F.natDegree ≤ d) (k : ℕ) :
    F.coeff k =
      ∑ n ∈ Finset.range (d + 1),
        (signedStirlingFirst n k : ℚ) / (n.factorial : ℚ) * fwdDiff F n := by
  conv_lhs => rw [newton_forward_difference_inversion F hdeg]
  change (Polynomial.lcoeff ℚ k) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  change fwdDiff F n / (n.factorial : ℚ) * (signedStirlingFirst n k : ℚ) = _
  ring

/-- Dual rational monomial-isolation identity: for all `j ≤ d` and `k ≤ d`,
`∑_{a=0}^d (∑_{n=a}^d (-1)^(n-a) C(n,a) s(n,j)/n!) * a^k = δ_{k, j}`. -/
theorem rational_monomial_isolation_identity {d j k : ℕ} (hk : k ≤ d) :
    ∑ a ∈ Finset.range (d + 1),
      (∑ n ∈ Finset.range (d + 1),
        if a ≤ n then
          (-1 : ℚ) ^ (n - a) * (n.choose a : ℚ) *
            ((signedStirlingFirst n j : ℚ) / (n.factorial : ℚ))
        else 0) * (a : ℚ) ^ k =
      if k = j then 1 else 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℚ).natDegree ≤ d := by
    simpa [Polynomial.natDegree_X_pow] using hk
  have hcoeff := coeff_eq_sum_signedStirlingFirst_mul_fwdDiff (Polynomial.X ^ k : Polynomial ℚ) hdeg j
  rw [Polynomial.coeff_X_pow] at hcoeff
  have hrhs : (if j = k then (1 : ℚ) else 0) = if k = j then 1 else 0 := by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [hrhs] at hcoeff
  rw [hcoeff]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  unfold fwdDiff
  rw [Finset.mul_sum]
  have hfilt : (Finset.range (d + 1)).filter (fun a => a ≤ n) = Finset.range (n + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [show (∑ a ∈ Finset.range (d + 1),
      (if a ≤ n then
        (-1 : ℚ) ^ (n - a) * (n.choose a : ℚ) *
          ((signedStirlingFirst n j : ℚ) / (n.factorial : ℚ))
      else 0) * (a : ℚ) ^ k) =
      ∑ a ∈ (Finset.range (d + 1)).filter (fun a => a ≤ n),
        (-1 : ℚ) ^ (n - a) * (n.choose a : ℚ) *
          ((signedStirlingFirst n j : ℚ) / (n.factorial : ℚ)) * (a : ℚ) ^ k by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring]
  rw [hfilt]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-! ## Section 3: Polynomial-Derivative Proof of Cauchy's Cycle-Index Formula -/

/-- Individual truncated cycle-index factor `P_{i+1}(t) = ∑_{a=0}^N (u^a / (a! (i+1)^a)) t^{(i+1)a}`
in `(ℚ[u])[t]`. -/
private noncomputable def cycleFactor (N : ℕ) (i : Fin N) : Polynomial (Polynomial ℚ) :=
  ∑ a : Fin (N + 1),
    Polynomial.C (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ a.1 * a.1.factorial : ℕ) : ℚ)) *
      Polynomial.X ^ a.1) * Polynomial.X ^ ((i.1 + 1) * a.1)

/-- Truncated cycle-index product `P(t) = ∏_{m=1}^N P_m(t)` in `(ℚ[u])[t]`. -/
private noncomputable def cycleProd (N : ℕ) : Polynomial (Polynomial ℚ) :=
  ∏ i : Fin N, cycleFactor N i

private lemma cycleFactor_eval_zero (N : ℕ) (i : Fin N) :
    (cycleFactor N i).eval 0 = 1 := by
  unfold cycleFactor
  change (Polynomial.evalRingHom (0 : Polynomial ℚ)) _ = 1
  rw [map_sum]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · simp
  · intro a _ ha0
    have hpos : (i.1 + 1) * a.1 ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero i.1) (Fin.val_ne_of_ne ha0)
    simp [zero_pow hpos]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cycleProd_coeff_zero (N : ℕ) : (cycleProd N).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, cycleProd, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun i _ => cycleFactor_eval_zero N i

private lemma X_pow_dvd_cycleFactor_deriv_sub (N : ℕ) (i : Fin N) :
    (Polynomial.X : Polynomial (Polynomial ℚ)) ^ N ∣
      ((cycleFactor N i).derivative -
        Polynomial.C Polynomial.X * Polynomial.X ^ i.1 * cycleFactor N i) := by
  have hderiv : (cycleFactor N i).derivative =
      Polynomial.C Polynomial.X * Polynomial.X ^ i.1 *
        ∑ b : Fin N,
          Polynomial.C (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ b.1 * b.1.factorial : ℕ) : ℚ)) *
            Polynomial.X ^ b.1) * Polynomial.X ^ ((i.1 + 1) * b.1) := by
    unfold cycleFactor
    rw [map_sum, Fin.sum_univ_succ, Finset.mul_sum]
    have h0 : Polynomial.derivative
        (Polynomial.C (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ (0 : Fin (N + 1)).1 *
          (0 : Fin (N + 1)).1.factorial : ℕ) : ℚ)) * Polynomial.X ^ (0 : Fin (N + 1)).1) *
          Polynomial.X ^ ((i.1 + 1) * (0 : Fin (N + 1)).1)) = 0 := by
      simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Fin.val_succ]
    have hm_ne : ((i.1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero i.1)
    have hb_ne : ((b.1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero b.1)
    have hpow_ne : (((i.1 + 1) ^ b.1 : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.succ_ne_zero i.1))
    have hfac_ne : ((b.1.factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero b.1)
    have hq_eq : (1 : ℚ) / (((i.1 + 1) ^ (b.1 + 1) * (b.1 + 1).factorial : ℕ) : ℚ) *
        (((i.1 + 1) * (b.1 + 1) : ℕ) : ℚ) =
        (1 : ℚ) / (((i.1 + 1) ^ b.1 * b.1.factorial : ℕ) : ℚ) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hm_ne, hb_ne, hpow_ne, hfac_ne]
    have hexp : (i.1 + 1) * (b.1 + 1) - 1 = i.1 + (i.1 + 1) * b.1 := by
      have : (i.1 + 1) * (b.1 + 1) = (i.1 + 1) * b.1 + (i.1 + 1) := by ring
      omega
    rw [hexp, pow_add (Polynomial.X : Polynomial (Polynomial ℚ)) i.1,
      pow_succ' (Polynomial.X : Polynomial ℚ) b.1]
    have hcoeff_eq :
        Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ (b.1 + 1) * (b.1 + 1).factorial : ℕ) : ℚ)) *
            (Polynomial.X * Polynomial.X ^ b.1) *
            (((i.1 + 1) * (b.1 + 1) : ℕ) : Polynomial ℚ) =
        Polynomial.X *
          (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ b.1 * b.1.factorial : ℕ) : ℚ)) *
            Polynomial.X ^ b.1) := by
      have hCn : (((i.1 + 1) * (b.1 + 1) : ℕ) : Polynomial ℚ) =
          Polynomial.C (((i.1 + 1) * (b.1 + 1) : ℕ) : ℚ) := by simp
      rw [hCn]
      calc Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ (b.1 + 1) * (b.1 + 1).factorial : ℕ) : ℚ)) *
              (Polynomial.X * Polynomial.X ^ b.1) *
              Polynomial.C (((i.1 + 1) * (b.1 + 1) : ℕ) : ℚ)
          = Polynomial.X *
              (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ (b.1 + 1) * (b.1 + 1).factorial : ℕ) : ℚ) *
                (((i.1 + 1) * (b.1 + 1) : ℕ) : ℚ)) * Polynomial.X ^ b.1) := by
            rw [Polynomial.C_mul]; ring
        _ = Polynomial.X *
              (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ b.1 * b.1.factorial : ℕ) : ℚ)) *
                Polynomial.X ^ b.1) := by rw [hq_eq]
    rw [hcoeff_eq, Polynomial.C_mul]
    ring
  have hsplit : cycleFactor N i =
      (∑ b : Fin N,
          Polynomial.C (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ b.1 * b.1.factorial : ℕ) : ℚ)) *
            Polynomial.X ^ b.1) * Polynomial.X ^ ((i.1 + 1) * b.1)) +
      Polynomial.C (Polynomial.C ((1 : ℚ) / (((i.1 + 1) ^ N * N.factorial : ℕ) : ℚ)) *
        Polynomial.X ^ N) * Polynomial.X ^ ((i.1 + 1) * N) := by
    unfold cycleFactor
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hderiv, hsplit, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hle : N ≤ (i.1 + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i.1)
  have hdvd_pow : (Polynomial.X : Polynomial (Polynomial ℚ)) ^ N ∣
      Polynomial.X ^ ((i.1 + 1) * N) := pow_dvd_pow _ hle
  exact dvd_neg.2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd_pow _) _)

private lemma derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (f i).derivative * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun heq => ha (heq ▸ hi)
    have herase : (insert a t).erase i = insert a (t.erase i) := Finset.erase_insert_of_ne hne.symm
    have hnot : a ∉ t.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hnot]
    ring

private lemma one_sub_X_mul_geom_sum {R : Type*} [CommRing R] (N : ℕ) :
    (1 - (Polynomial.X : Polynomial R)) * (∑ i ∈ Finset.range N, Polynomial.X ^ i) =
      1 - Polynomial.X ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma X_pow_dvd_cycleProd_diff_eq (N : ℕ) :
    (Polynomial.X : Polynomial (Polynomial ℚ)) ^ N ∣
      ((1 - Polynomial.X) * (cycleProd N).derivative -
        Polynomial.C Polynomial.X * cycleProd N) := by
  have hprod_deriv :
      (cycleProd N).derivative -
        Polynomial.C Polynomial.X * (∑ i : Fin N, Polynomial.X ^ i.1) * cycleProd N =
      ∑ i : Fin N,
        ((cycleFactor N i).derivative -
          Polynomial.C Polynomial.X * Polynomial.X ^ i.1 * cycleFactor N i) *
        ∏ j ∈ Finset.univ.erase i, cycleFactor N j := by
    unfold cycleProd
    rw [derivative_finset_prod, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have herase : cycleFactor N i * ∏ j ∈ Finset.univ.erase i, cycleFactor N j =
        ∏ j : Fin N, cycleFactor N j := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)
    rw [sub_mul, mul_assoc (Polynomial.C Polynomial.X * Polynomial.X ^ i.1), herase]
  have hdvd_mid : (Polynomial.X : Polynomial (Polynomial ℚ)) ^ N ∣
      ((cycleProd N).derivative -
        Polynomial.C Polynomial.X * (∑ i : Fin N, Polynomial.X ^ i.1) * cycleProd N) := by
    rw [hprod_deriv]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (X_pow_dvd_cycleFactor_deriv_sub N i) _
  have hgeom : (1 - (Polynomial.X : Polynomial (Polynomial ℚ))) * (∑ i : Fin N, Polynomial.X ^ i.1) =
      1 - Polynomial.X ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (Polynomial.X : Polynomial (Polynomial ℚ)) ^ k)]
    exact one_sub_X_mul_geom_sum N
  have hdecomp :
      (1 - Polynomial.X) * (cycleProd N).derivative - Polynomial.C Polynomial.X * cycleProd N =
      (1 - Polynomial.X) *
        ((cycleProd N).derivative -
          Polynomial.C Polynomial.X * (∑ i : Fin N, Polynomial.X ^ i.1) * cycleProd N) -
      Polynomial.C Polynomial.X * Polynomial.X ^ N * cycleProd N := by
    linear_combination Polynomial.C Polynomial.X * cycleProd N * hgeom
  rw [hdecomp]
  exact dvd_sub (dvd_mul_of_dvd_right hdvd_mid _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _)

/-- Exact polynomial identity `(n! : ℚ[u]) * (cycleProd N).coeff n = ∏_{i < n} (u + i)` for `n ≤ N`. -/
private lemma factorial_mul_cycleProd_coeff (N : ℕ) :
    ∀ n ≤ N,
      ((n.factorial : ℕ) : Polynomial ℚ) * (cycleProd N).coeff n =
        (risingPoly n).map (Nat.castRingHom ℚ) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [cycleProd_coeff_zero, risingPoly]
  | succ n ih =>
    intro hn
    have hn_lt : n < N := by omega
    have hcoeff0 : ((1 - Polynomial.X) * (cycleProd N).derivative -
        Polynomial.C Polynomial.X * cycleProd N).coeff n = 0 := by
      rcases X_pow_dvd_cycleProd_diff_eq N with ⟨Q, hQ⟩
      rw [hQ, Polynomial.coeff_X_pow_mul']
      simp [show ¬ N ≤ n by omega]
    have hsub : ((1 - Polynomial.X) * (cycleProd N).derivative -
        Polynomial.C Polynomial.X * cycleProd N).coeff n =
        ((n + 1 : ℕ) : Polynomial ℚ) * (cycleProd N).coeff (n + 1) -
          (Polynomial.X + Polynomial.C (n : ℚ)) * (cycleProd N).coeff n := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_derivative]
      have hXD : (Polynomial.X * (cycleProd N).derivative).coeff n =
          ((n : ℕ) : Polynomial ℚ) * (cycleProd N).coeff n := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast
          ring
      rw [hXD]
      have hCn : Polynomial.C (n : ℚ) = ((n : ℕ) : Polynomial ℚ) := by simp
      rw [hCn]
      push_cast
      ring
    rw [hsub, sub_eq_zero] at hcoeff0
    have hstep : ((n + 1 : ℕ) : Polynomial ℚ) * (cycleProd N).coeff (n + 1) =
        (Polynomial.X + Polynomial.C (n : ℚ)) * (cycleProd N).coeff n := hcoeff0
    have hih := ih (by omega)
    unfold risingPoly at hih ⊢
    rw [Finset.prod_range_succ, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Nat.factorial_succ, Nat.cast_mul]
    simp only [Nat.coe_castRingHom]
    rw [mul_comm ((n + 1 : ℕ) : Polynomial ℚ), mul_assoc, hstep, mul_left_comm, hih, mul_comm]

/-- **Cauchy's Cycle-Index Formula for Unsigned Stirling Numbers of the First Kind** (proved via
truncated polynomial derivatives, with zero `PowerSeries` and zero `Equiv.Perm`). -/
theorem cauchy_cycle_index_stirling {N n k : ℕ} (hn : n ≤ N) :
    (unsignedStirlingFirst n k : ℚ) / (n.factorial : ℚ) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N → Fin (N + 1) =>
          (∑ i : Fin N, (i.1 + 1) * (a i).1 = n) ∧ (∑ i : Fin N, (a i).1 = k)),
        ∏ i : Fin N, (1 : ℚ) / (((i.1 + 1) ^ (a i).1 * (a i).1.factorial : ℕ) : ℚ) := by
  have hexp : cycleProd N =
      ∑ a : Fin N → Fin (N + 1),
        Polynomial.C
          (Polynomial.C (∏ i : Fin N, (1 : ℚ) / (((i.1 + 1) ^ (a i).1 * (a i).1.factorial : ℕ) : ℚ)) *
            Polynomial.X ^ (∑ i : Fin N, (a i).1)) *
        Polynomial.X ^ (∑ i : Fin N, (i.1 + 1) * (a i).1) := by
    unfold cycleProd cycleFactor
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hcoeff_n : (cycleProd N).coeff n =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N → Fin (N + 1) =>
          ∑ i : Fin N, (i.1 + 1) * (a i).1 = n),
        Polynomial.C (∏ i : Fin N, (1 : ℚ) / (((i.1 + 1) ^ (a i).1 * (a i).1.factorial : ℕ) : ℚ)) *
          Polynomial.X ^ (∑ i : Fin N, (a i).1) := by
    rw [hexp]
    change (Polynomial.lcoeff (Polynomial ℚ) n) _ = _
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases h : ∑ i : Fin N, (i.1 + 1) * (a i).1 = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hcoeff_nk : ((cycleProd N).coeff n).coeff k =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N → Fin (N + 1) =>
          (∑ i : Fin N, (i.1 + 1) * (a i).1 = n) ∧ (∑ i : Fin N, (a i).1 = k)),
        ∏ i : Fin N, (1 : ℚ) / (((i.1 + 1) ^ (a i).1 * (a i).1.factorial : ℕ) : ℚ) := by
    rw [hcoeff_n]
    change (Polynomial.lcoeff ℚ k) _ = _
    rw [map_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h1 h2 h3
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, h2.2, ↓reduceIte]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have hne : k ≠ ∑ i : Fin N, (a i).1 := fun heq => h2 ⟨h1, heq.symm⟩
      simp [hne]
    · exact absurd h3.1 h1
    · simp
  have hrel := congr_arg (fun P : Polynomial ℚ => P.coeff k) (factorial_mul_cycleProd_coeff N n hn)
  have hCn : ((n.factorial : ℕ) : Polynomial ℚ) = Polynomial.C (n.factorial : ℚ) := by simp
  rw [hCn, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hrel
  change (n.factorial : ℚ) * ((cycleProd N).coeff n).coeff k = (unsignedStirlingFirst n k : ℚ) at hrel
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [← hcoeff_nk, ← hrel, mul_div_cancel_left₀ _ hfac_ne]

/-! ## Section 4: Core Arithmetic Inequality (Domino Injection + Covering Bound) & `pLocalSubring` Integrality -/

/-- Non-deprecated `padicValNat` helpers via `Nat.factorization`. -/
private lemma padicValNat_eq_factorization {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp.out]

private lemma padicValNat_one' {p : ℕ} [hp : Fact p.Prime] : padicValNat p 1 = 0 := by
  rw [padicValNat_eq_factorization]; simp

private lemma padicValNat_mul' {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [padicValNat_eq_factorization, padicValNat_eq_factorization, padicValNat_eq_factorization,
    Nat.factorization_mul ha hb, Finsupp.add_apply]

private lemma padicValNat_pow' {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (n : ℕ) :
    padicValNat p (a ^ n) = n * padicValNat p a := by
  rw [padicValNat_eq_factorization, padicValNat_eq_factorization, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]

private lemma padicValNat_prime_pow' {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p (p ^ n) = n := by
  rw [padicValNat_eq_factorization, Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same]

private lemma padicValNat_le_of_dvd' {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hb : b ≠ 0)
    (h : a ∣ b) : padicValNat p a ≤ padicValNat p b := by
  have ha : a ≠ 0 := fun ha0 => hb (zero_dvd_iff.1 (ha0 ▸ h))
  rw [padicValNat_eq_factorization, padicValNat_eq_factorization]
  exact (Nat.factorization_le_iff_dvd ha hb).2 h p

/-- Multiplying by `p` preserves the base-`p` digit sum. -/
lemma digitSum_mul_base {p : ℕ} (hp : 2 ≤ p) (b : ℕ) : digitSum p (p * b) = digitSum p b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_def' (by omega) (Nat.mul_pos (by omega) hb), List.sum_cons,
      Nat.mul_mod_right, zero_add, Nat.mul_div_cancel_left b (by omega)]

/-- Exact shift law for factorial `p`-adic valuations: `v_p((p * b)!) = b + v_p(b!)`. -/
lemma padicValNat_factorial_mul_prime {p : ℕ} [hp : Fact p.Prime] (b : ℕ) :
    padicValNat p (p * b).factorial = b + padicValNat p b.factorial := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have h1 := sub_one_mul_padicValNat_factorial_eq (p := p) (p * b)
  have h2 := sub_one_mul_padicValNat_factorial_eq (p := p) b
  rw [digitSum_mul_base hp2 b] at h1
  have hds_le : digitSum p b ≤ b := by
    have hsum := eq_sum_digits_pow (b := p) b
    rw [digitSum_eq_sum_range]
    calc ∑ m ∈ Finset.range (Nat.digits p b).length, (Nat.digits p b).getD m 0
        ≤ ∑ m ∈ Finset.range (Nat.digits p b).length, (Nat.digits p b).getD m 0 * p ^ m :=
          Finset.sum_le_sum fun m _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos)
      _ = b := hsum.symm
  have hmul : (p - 1) * padicValNat p (p * b).factorial = (p - 1) * (b + padicValNat p b.factorial) := by
    rw [mul_add, h1, h2]
    have hpb : p * b = (p - 1) * b + b := by
      have : (p - 1 + 1) * b = p * b := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul

/-- Iterated shift law: `v_p((p ^ e * b)!) = (∑_{i < e} p ^ i) * b + v_p(b!)`. -/
lemma padicValNat_factorial_pow_mul {p : ℕ} [hp : Fact p.Prime] (e b : ℕ) :
    padicValNat p (p ^ e * b).factorial = (∑ i ∈ Finset.range e, p ^ i) * b + padicValNat p b.factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, padicValNat_factorial_mul_prime, ih, Finset.sum_range_succ]
    ring

/-- Sum of `p`-adic valuations of factorials is superadditive: `∑ v_p(a_i!) ≤ v_p((∑ a_i)!)`. -/
lemma sum_padicValNat_factorial_le {ι : Type*} [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]
    (S : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ S, padicValNat p (a i).factorial ≤ padicValNat p (∑ i ∈ S, a i).factorial := by
  have hdvd : (∏ i ∈ S, (a i).factorial) ∣ (∑ i ∈ S, a i).factorial := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hmul : (a x).factorial * (∑ i ∈ T, a i).factorial ∣ (a x + ∑ i ∈ T, a i).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a x) (∑ i ∈ T, a i))
        rw [Nat.add_sub_cancel_left] at hch
        exact ⟨(a x + ∑ i ∈ T, a i).choose (a x), by linarith⟩
      exact dvd_trans (mul_dvd_mul_left _ ih) hmul
  have hval_prod : ∀ T : Finset ι,
      padicValNat p (∏ i ∈ T, (a i).factorial) = ∑ i ∈ T, padicValNat p (a i).factorial := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [padicValNat_one']
    | @insert x U hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx,
        padicValNat_mul' (Nat.factorial_ne_zero _)
          (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _), ih]
  rw [← hval_prod S]
  exact padicValNat_le_of_dvd' (Nat.factorial_ne_zero _) hdvd

/-- Helper: `padicValNat p x.factorial = ∑ j ∈ Ico 1 (d + 1), x / p ^ j` for `x ≤ d`. -/
private lemma padicValNat_factorial_eq_sum_Ico {p : ℕ} [hp : Fact p.Prime] {d x : ℕ} (hx : x ≤ d) :
    padicValNat p x.factorial = ∑ j ∈ Finset.Ico 1 (d + 1), x / p ^ j := by
  rw [Nat.padicValNat_def]
  have hlog : Nat.log p x < d + 1 := by
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simp
    · apply Nat.log_lt_of_lt_pow (Nat.ne_of_gt hx_pos)
      calc x ≤ d := hx
        _ < 2 ^ d := Nat.lt_two_pow_self
        _ ≤ p ^ d := Nat.pow_le_pow_left hp.out.two_le d
        _ < p ^ (d + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self d)
  exact multiplicity_factorial hlog

/-- Helper: `x % p ^ (j + 1) = x % p ^ j + (x / p ^ j % p) * p ^ j`. -/
private lemma mod_pow_succ_eq {p : ℕ} (hp : 0 < p) (x j : ℕ) :
    x % p ^ (j + 1) = x % p ^ j + (x / p ^ j % p) * p ^ j := by
  have hpj : 0 < p ^ j := Nat.pow_pos hp
  have h1 : p ^ j * (x / p ^ j) + x % p ^ j = x := Nat.div_add_mod x (p ^ j)
  have h2 : p * (x / p ^ j / p) + x / p ^ j % p = x / p ^ j := Nat.div_add_mod (x / p ^ j) p
  have hlt1 : x % p ^ j < p ^ j := Nat.mod_lt x hpj
  have hlt2 : x / p ^ j % p < p := Nat.mod_lt _ hp
  have hbound : x % p ^ j + (x / p ^ j % p) * p ^ j < p ^ (j + 1) := by
    rw [pow_succ']
    have hmul : (x / p ^ j % p + 1) * p ^ j ≤ p * p ^ j :=
      Nat.mul_le_mul_right (p ^ j) (by omega)
    nlinarith
  have hdecomp : x = p ^ (j + 1) * (x / p ^ j / p) + (x % p ^ j + (x / p ^ j % p) * p ^ j) := by
    rw [pow_succ']
    nlinarith
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]

/-- Helper: base-`p` truncation expansion `x % p ^ j = ∑ u < j, (x / p ^ u % p) * p ^ u`. -/
private lemma mod_pow_eq_sum_digits {p : ℕ} (hp : 0 < p) (x j : ℕ) :
    x % p ^ j = ∑ u ∈ Finset.range j, (x / p ^ u % p) * p ^ u := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, mod_pow_succ_eq hp]

/-- Helper: if `d / p ^ i % p = 0` for all `i ∈ [j₁, j₂)`, then `d % p ^ j₂ = d % p ^ j₁`. -/
private lemma mod_pow_eq_of_digits_zero {p d j₁ j₂ : ℕ} (hp : 0 < p) (h12 : j₁ ≤ j₂)
    (hzero : ∀ i, j₁ ≤ i → i < j₂ → d / p ^ i % p = 0) :
    d % p ^ j₂ = d % p ^ j₁ := by
  induction j₂ with
  | zero =>
    have : j₁ = 0 := by omega
    subst this; rfl
  | succ j₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · rw [mod_pow_succ_eq hp, hzero j₂ (by omega) (Nat.lt_succ_self j₂), zero_mul, add_zero]
      exact ih (by omega) (fun i h1 h2 => hzero i h1 (Nat.lt_succ_of_lt h2))

/-- Helper: penalty comparison `e - 1 ≤ (∑_{i < e} p ^ i) - e` for all `p ≥ 2` and `e : ℕ`. -/
private lemma sub_one_le_geom_sum_sub {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    e ≤ ∑ i ∈ Finset.range e, p ^ i ∧ e - 1 ≤ (∑ i ∈ Finset.range e, p ^ i) - e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
    rcases e with _ | e'
    · simp
    · have hpow2 : 2 ≤ p ^ (e' + 1) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (e' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- **Core Grouped Arithmetic Inequality (Domino Injection + Covering Bound)**:
For ANY prime `p`, ANY `d : ℕ`, and ANY grouped multiplicities `b : ℕ → ℕ` with
`∑_{e < E} p ^ e * b e ≤ d` and `k = ∑_{e < E} b e`, we have
`v_p(d.choose k) + ∑_{e < E} (e * b e + v_p((b e)!)) ≤ v_p(d!) + nz_p(d + 1) - 1`. -/
theorem padicValNat_grouped_cycle_bound {p : ℕ} [hp : Fact p.Prime] (d E : ℕ) (b : ℕ → ℕ)
    (hsum_le : ∑ e ∈ Finset.range E, p ^ e * b e ≤ d) :
    let k := ∑ e ∈ Finset.range E, b e
    padicValNat p (d.choose k) +
        ∑ e ∈ Finset.range E, (e * b e + padicValNat p (b e).factorial) ≤
      padicValNat p d.factorial + nzDigits p (d + 1) - 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  set k := ∑ e ∈ Finset.range E, b e
  set r := d - ∑ e ∈ Finset.range E, p ^ e * b e
  have hr_add : r + ∑ e ∈ Finset.range E, p ^ e * b e = d := Nat.sub_add_cancel hsum_le
  have hk_le_d : k ≤ d := by
    calc k = ∑ e ∈ Finset.range E, b e := rfl
      _ ≤ ∑ e ∈ Finset.range E, p ^ e * b e :=
          Finset.sum_le_sum fun e _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos hp_pos)
      _ ≤ d := hsum_le
  -- Carry functions `ε j` (for `k + (d - k) = d`) and `c j` (for `r + ∑ p^e b_e = d`)
  let eps : ℕ → ℕ := fun j => d / p ^ j - (k / p ^ j + (d - k) / p ^ j)
  let c : ℕ → ℕ := fun j => d / p ^ j - (r / p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) / p ^ j)
  have heps_le_div : ∀ j : ℕ, k / p ^ j + (d - k) / p ^ j ≤ d / p ^ j := by
    intro j
    have hpj : 0 < p ^ j := Nat.pow_pos hp_pos
    have h1 := Nat.div_add_mod k (p ^ j)
    have h2 := Nat.div_add_mod (d - k) (p ^ j)
    have h3 := Nat.div_add_mod d (p ^ j)
    have hmod_d : d % p ^ j < p ^ j := Nat.mod_lt d hpj
    have hkd : k + (d - k) = d := Nat.add_sub_of_le hk_le_d
    have hlt : p ^ j * (k / p ^ j + (d - k) / p ^ j) < p ^ j * (d / p ^ j + 1) := by
      rw [mul_add, mul_add, mul_one]
      have h01 : 0 ≤ k % p ^ j := Nat.zero_le _
      have h02 : 0 ≤ (d - k) % p ^ j := Nat.zero_le _
      linarith
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have heps_rel : ∀ j : ℕ,
      p ^ j * eps j + d % p ^ j = k % p ^ j + (d - k) % p ^ j := by
    intro j
    have hle := heps_le_div j
    have h1 := Nat.div_add_mod k (p ^ j)
    have h2 := Nat.div_add_mod (d - k) (p ^ j)
    have h3 := Nat.div_add_mod d (p ^ j)
    have hkd : k + (d - k) = d := Nat.add_sub_of_le hk_le_d
    have hsub : p ^ j * (k / p ^ j + (d - k) / p ^ j) + p ^ j * eps j = p ^ j * (d / p ^ j) := by
      dsimp only [eps]
      rw [← mul_add, Nat.add_sub_of_le hle]
    rw [mul_add] at hsub
    omega
  have heps_le_one : ∀ j : ℕ, eps j ≤ 1 := by
    intro j
    have hpj : 0 < p ^ j := Nat.pow_pos hp_pos
    have hrel := heps_rel j
    have hmk : k % p ^ j < p ^ j := Nat.mod_lt _ hpj
    have hmdk : (d - k) % p ^ j < p ^ j := Nat.mod_lt _ hpj
    have hlt : p ^ j * eps j < p ^ j * 2 := by
      have : p ^ j * 2 = p ^ j + p ^ j := by ring
      have h0 : 0 ≤ d % p ^ j := Nat.zero_le _
      linarith
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have heps_eq_one_iff : ∀ j : ℕ, eps j = 1 ↔ d % p ^ j < k % p ^ j := by
    intro j
    have hpj : 0 < p ^ j := Nat.pow_pos hp_pos
    have hrel := heps_rel j
    have hle1 := heps_le_one j
    have hmdk : (d - k) % p ^ j < p ^ j := Nat.mod_lt _ hpj
    constructor
    · intro h1; rw [h1, mul_one] at hrel; omega
    · intro hlt
      by_contra hne
      have h0 : eps j = 0 := by omega
      rw [h0, mul_zero, zero_add] at hrel
      have h0le : 0 ≤ (d - k) % p ^ j := Nat.zero_le _
      omega
  have hc_le_div : ∀ j : ℕ,
      r / p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) / p ^ j ≤ d / p ^ j := by
    intro j
    have hpj : 0 < p ^ j := Nat.pow_pos hp_pos
    have hsum_terms : p ^ j * (r / p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) / p ^ j) +
        (r % p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j) = d := by
      rw [mul_add, Finset.mul_sum]
      have h1 := Nat.div_add_mod r (p ^ j)
      have h2 : ∑ e ∈ Finset.range E, p ^ j * ((p ^ e * b e) / p ^ j) +
          ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j =
          ∑ e ∈ Finset.range E, p ^ e * b e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => Nat.div_add_mod _ _
      linarith
    have h3 := Nat.div_add_mod d (p ^ j)
    have hmod_d : d % p ^ j < p ^ j := Nat.mod_lt d hpj
    have hlt : p ^ j * (r / p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) / p ^ j) <
        p ^ j * (d / p ^ j + 1) := by
      rw [mul_add (p ^ j) (d / p ^ j) 1, mul_one]
      have h01 : 0 ≤ r % p ^ j := Nat.zero_le _
      have h02 : 0 ≤ ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j := Nat.zero_le _
      linarith
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hc_rel : ∀ j : ℕ,
      p ^ j * c j + d % p ^ j = r % p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j := by
    intro j
    have hle := hc_le_div j
    have h1 := Nat.div_add_mod r (p ^ j)
    have h2 : ∑ e ∈ Finset.range E, p ^ j * ((p ^ e * b e) / p ^ j) +
        ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j =
        ∑ e ∈ Finset.range E, p ^ e * b e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => Nat.div_add_mod _ _
    have h3 := Nat.div_add_mod d (p ^ j)
    have hsub : p ^ j * (r / p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) / p ^ j) +
        p ^ j * c j = p ^ j * (d / p ^ j) := by
      dsimp only [c]
      rw [← mul_add, Nat.add_sub_of_le hle]
    rw [mul_add, Finset.mul_sum] at hsub
    linarith
  have hc_eq_zero_iff : ∀ j : ℕ,
      c j = 0 ↔ r % p ^ j + ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j = d % p ^ j := by
    intro j
    have hpj : 0 < p ^ j := Nat.pow_pos hp_pos
    have hrel := hc_rel j
    constructor
    · intro h0; rw [h0, mul_zero, zero_add] at hrel; exact hrel.symm
    · intro heq
      have : p ^ j * c j = 0 := by omega
      exact (mul_eq_zero.1 this).resolve_left (Nat.ne_of_gt hpj)
  -- Express `v_p(d.choose k)` and `v_p(d!)` in terms of `eps` and `c`
  have hval_choose : padicValNat p (d.choose k) = ∑ j ∈ Finset.Ico 1 (d + 1), eps j := by
    have hch := Nat.choose_mul_factorial_mul_factorial hk_le_d
    have hch_ne : d.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk_le_d)
    have hv : padicValNat p (d.choose k) + padicValNat p k.factorial +
        padicValNat p (d - k).factorial = padicValNat p d.factorial := by
      rw [← hch, padicValNat_mul' (mul_ne_zero hch_ne (Nat.factorial_ne_zero k)) (Nat.factorial_ne_zero _),
        padicValNat_mul' hch_ne (Nat.factorial_ne_zero k)]
    rw [padicValNat_factorial_eq_sum_Ico (d := d) le_rfl,
      padicValNat_factorial_eq_sum_Ico (d := d) hk_le_d,
      padicValNat_factorial_eq_sum_Ico (d := d) (Nat.sub_le d k)] at hv
    have hsum_add : (∑ j ∈ Finset.Ico 1 (d + 1), eps j) +
        (∑ j ∈ Finset.Ico 1 (d + 1), k / p ^ j) +
        (∑ j ∈ Finset.Ico 1 (d + 1), (d - k) / p ^ j) =
        ∑ j ∈ Finset.Ico 1 (d + 1), d / p ^ j := by
      rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [eps]
      exact Nat.sub_add_cancel (heps_le_div j)
    omega
  have hval_d_split :
      padicValNat p d.factorial =
        padicValNat p r.factorial +
          (∑ e ∈ Finset.range E, padicValNat p (p ^ e * b e).factorial) +
          ∑ j ∈ Finset.Ico 1 (d + 1), c j := by
    rw [padicValNat_factorial_eq_sum_Ico (d := d) le_rfl,
      padicValNat_factorial_eq_sum_Ico (d := d) (Nat.sub_le d _)]
    have he_le : ∀ e ∈ Finset.range E, p ^ e * b e ≤ d := fun e he =>
      le_trans (Finset.single_le_sum (f := fun e => p ^ e * b e) (fun _ _ => Nat.zero_le _) he) hsum_le
    have hsum_e : ∑ e ∈ Finset.range E, padicValNat p (p ^ e * b e).factorial =
        ∑ j ∈ Finset.Ico 1 (d + 1), ∑ e ∈ Finset.range E, (p ^ e * b e) / p ^ j := by
      rw [Finset.sum_congr rfl (fun e he => padicValNat_factorial_eq_sum_Ico (d := d) (he_le e he)),
        Finset.sum_comm]
    rw [hsum_e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]
    exact (Nat.add_sub_of_le (hc_le_div j)).symm
  -- Rewrite `∑ v_p((p^e b_e)!)` using `padicValNat_factorial_pow_mul`
  have hval_peb :
      ∑ e ∈ Finset.range E, padicValNat p (p ^ e * b e).factorial =
        (∑ e ∈ Finset.range E, (e * b e + padicValNat p (b e).factorial)) +
          ∑ e ∈ Finset.range E, ((∑ i ∈ Finset.range e, p ^ i) - e) * b e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [padicValNat_factorial_pow_mul]
    have hge : e ≤ ∑ i ∈ Finset.range e, p ^ i := (sub_one_le_geom_sum_sub hp2 e).1
    have hmul : (∑ i ∈ Finset.range e, p ^ i) * b e =
        e * b e + ((∑ i ∈ Finset.range e, p ^ i) - e) * b e := by
      rw [← add_mul, Nat.add_sub_of_le hge]
    omega
  -- Define `S = {j ∈ Ico 1 (d + 1) | eps j = 1 ∧ c j = 0}` and split `S = S_good ⊔ S_bad`
  let S : Finset ℕ := (Finset.Ico 1 (d + 1)).filter (fun j => eps j = 1 ∧ c j = 0)
  let S_bad : Finset ℕ := S.filter (fun j => d / p ^ j % p = 0 ∧ c (j + 1) = 0)
  let S_good : Finset ℕ := S.filter (fun j => ¬ (d / p ^ j % p = 0 ∧ c (j + 1) = 0))
  have hS_split : S_good.card + S_bad.card = S.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have heps_le_c_add_S :
      ∑ j ∈ Finset.Ico 1 (d + 1), eps j ≤ (∑ j ∈ Finset.Ico 1 (d + 1), c j) + S.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := heps_le_one j
    split_ifs with h <;> omega
  -- Part A: Domino injection bounding `S_good.card ≤ nzDigits p (d + 1) - 1`
  have hS_good_bound : S_good.card ≤ nzDigits p (d + 1) - 1 := by
    rw [nzDigits_succ_sub_one_eq]
    set t := padicValNat p (d + 1)
    have hgt_t : ∀ j ∈ S, t < j := by
      intro j hj
      have hj_eps : d % p ^ j < k % p ^ j :=
        (heps_eq_one_iff j).1 (Finset.mem_filter.1 hj).2.1
      by_contra hle
      push Not at hle
      have hpj_dvd : p ^ j ∣ d + 1 := by
        have ht : p ^ t ∣ d + 1 := by
          rw [show t = multiplicity p (d + 1) from Nat.padicValNat_def]
          exact pow_multiplicity_dvd p (d + 1)
        exact dvd_trans (pow_dvd_pow p hle) ht
      have hd_mod : d % p ^ j = p ^ j - 1 := by
        obtain ⟨q, hq⟩ := hpj_dvd
        have hq_pos : 1 ≤ q := by
          by_contra hq0
          have hq0' : q = 0 := by omega
          rw [hq0', mul_zero] at hq
          omega
        have hpj_pos : 0 < p ^ j := Nat.pow_pos hp_pos
        have hd_rw : d = p ^ j * (q - 1) + (p ^ j - 1) := by
          have : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
            calc p ^ j * q = p ^ j * (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
              _ = p ^ j * (q - 1) + p ^ j := by ring
          omega
        rw [hd_rw, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p ^ j - 1 < p ^ j)]
      have hk_mod : k % p ^ j < p ^ j := Nat.mod_lt k (Nat.pow_pos hp_pos)
      omega
    have hex_domino : ∀ j ∈ S, ∃ i, j ≤ i ∧ d / p ^ i % p ≠ 0 := by
      intro j hj
      have hj_eps : d % p ^ j < k % p ^ j :=
        (heps_eq_one_iff j).1 (Finset.mem_filter.1 hj).2.1
      have hd_ge : p ^ j ≤ d := by
        by_contra hlt
        push Not at hlt
        have hk_lt : k < p ^ j := lt_of_le_of_lt hk_le_d hlt
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk_lt] at hj_eps
        omega
      by_contra hall
      push Not at hall
      have hd_lt : d < p ^ j := by
        have hlen := eq_sum_digits_pow (b := p) d
        have hbig : d = ∑ i ∈ Finset.range (max (Nat.digits p d).length j), (d / p ^ i % p) * p ^ i := by
          conv_lhs => rw [hlen]
          have hcongr : ∑ m ∈ Finset.range (Nat.digits p d).length, (Nat.digits p d).getD m 0 * p ^ m =
              ∑ m ∈ Finset.range (Nat.digits p d).length, (d / p ^ m % p) * p ^ m :=
            Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
          rw [hcongr]
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi; push Not at hi
          rw [div_pow_eq_zero_of_digits_length_le hp2 d i hi, Nat.zero_mod, zero_mul]
        have hmod_eq : d = d % p ^ j := by
          rw [mod_pow_eq_sum_digits hp_pos]
          conv_lhs => rw [hbig]
          symm
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi; push Not at hi
          rw [hall i hi, zero_mul]
        rw [hmod_eq]
        exact Nat.mod_lt d (Nat.pow_pos hp_pos)
      omega
    -- Define the domino map `m j` via `Nat.find`
    let mFun : ℕ → ℕ := fun j =>
      if hj : j ∈ S then Nat.find (hex_domino j hj) else 0
    have hm_maps : ∀ j ∈ S_good, mFun j ∈ (digitPositions p d).filter (fun i => t < i) := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
      dsimp only [mFun]
      simp only [hjS, ↓reduceDIte]
      have hspec := Nat.find_spec (hex_domino j hjS)
      rw [Finset.mem_filter, mem_digitPositions_iff hp2]
      exact ⟨hspec.2, lt_of_lt_of_le (hgt_t j hjS) hspec.1⟩
    have hm_inj : Set.InjOn mFun S_good := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact this hj₂ hj₁ heq.symm (Ne.symm hne) (by omega)
      have hj₁S : j₁ ∈ S := (Finset.mem_filter.1 hj₁).1
      have hj₂S : j₂ ∈ S := (Finset.mem_filter.1 hj₂).1
      have hj₁_not_bad : ¬ (d / p ^ j₁ % p = 0 ∧ c (j₁ + 1) = 0) := (Finset.mem_filter.1 hj₁).2
      dsimp only [mFun] at heq
      simp only [hj₁S, hj₂S, ↓reduceDIte] at heq
      have hspec₂ := Nat.find_spec (hex_domino j₂ hj₂S)
      have hj₂_le : j₂ ≤ Nat.find (hex_domino j₁ hj₁S) := heq ▸ hspec₂.1
      have hd_zero_range : ∀ i, j₁ ≤ i → i < j₂ → d / p ^ i % p = 0 := by
        intro i h1 h2
        have hlt_find : i < Nat.find (hex_domino j₁ hj₁S) := lt_of_lt_of_le h2 hj₂_le
        have hmin := Nat.find_min (hex_domino j₁ hj₁S) hlt_find
        push Not at hmin
        exact hmin h1
      have hd_j₁_zero : d / p ^ j₁ % p = 0 := hd_zero_range j₁ le_rfl hlt
      have hd_mod_eq : d % p ^ j₂ = d % p ^ j₁ := mod_pow_eq_of_digits_zero hp_pos (le_of_lt hlt) hd_zero_range
      have hc_j₂ : r % p ^ j₂ + ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ j₂ = d % p ^ j₂ :=
        (hc_eq_zero_iff j₂).1 (Finset.mem_filter.1 hj₂S).2.2
      have hd_mod_lt : d % p ^ j₂ < p ^ (j₁ + 1) := by
        rw [hd_mod_eq]
        exact lt_of_lt_of_le (Nat.mod_lt d (Nat.pow_pos hp_pos))
          (Nat.pow_le_pow_right hp_pos (Nat.le_succ j₁))
      have hpow_dvd : p ^ (j₁ + 1) ∣ p ^ j₂ := pow_dvd_pow p hlt
      have hmod_shrink : ∀ x : ℕ, x % p ^ j₂ < p ^ (j₁ + 1) → x % p ^ (j₁ + 1) = x % p ^ j₂ := by
        intro x hx
        rw [← Nat.mod_mod_of_dvd x hpow_dvd, Nat.mod_eq_of_lt hx]
      have hr_sh : r % p ^ (j₁ + 1) = r % p ^ j₂ :=
        hmod_shrink r (lt_of_le_of_lt (hc_j₂ ▸ Nat.le_add_right _ _) hd_mod_lt)
      have hb_sh : ∀ e ∈ Finset.range E, (p ^ e * b e) % p ^ (j₁ + 1) = (p ^ e * b e) % p ^ j₂ := by
        intro e he
        apply hmod_shrink
        have hle_sum : (p ^ e * b e) % p ^ j₂ ≤ ∑ e' ∈ Finset.range E, (p ^ e' * b e') % p ^ j₂ :=
          Finset.single_le_sum (f := fun e' => (p ^ e' * b e') % p ^ j₂) (fun _ _ => Nat.zero_le _) he
        exact lt_of_le_of_lt (le_trans hle_sum (hc_j₂ ▸ Nat.le_add_left _ _)) hd_mod_lt
      have hd_sh : d % p ^ (j₁ + 1) = d % p ^ j₂ := hmod_shrink d hd_mod_lt
      have hc_j₁_succ : c (j₁ + 1) = 0 := by
        rw [hc_eq_zero_iff, hr_sh, Finset.sum_congr rfl hb_sh, hd_sh]
        exact hc_j₂
      exact hj₁_not_bad ⟨hd_j₁_zero, hc_j₁_succ⟩
    exact Finset.card_le_card_of_injOn mFun hm_maps hm_inj
  -- Part B: Covering bound `S_bad.card ≤ ∑ e < E, ((∑ i < e, p^i) - e) * b e`
  have hS_bad_bound : S_bad.card ≤ ∑ e ∈ Finset.range E, ((∑ i ∈ Finset.range e, p ^ i) - e) * b e := by
    let cover : Finset ℕ :=
      (Finset.range E).biUnion fun e =>
        (digitPositions p (b e)).biUnion fun u => Finset.Ioo u (u + e)
    have hsub : S_bad ⊆ cover := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
      have hbad : d / p ^ j % p = 0 ∧ c (j + 1) = 0 := (Finset.mem_filter.1 hj).2
      have hj_eps : d % p ^ j < k % p ^ j :=
        (heps_eq_one_iff j).1 (Finset.mem_filter.1 hjS).2.1
      by_contra hnot
      -- If `j ∉ cover`, then for every `e < E` and `u < j`, `(b e)_u ≠ 0 → u + e ≤ j`
      have hbe_le : ∀ e ∈ Finset.range E, b e % p ^ j ≤ (p ^ e * b e) % p ^ (j + 1) := by
        intro e he
        rw [mod_pow_eq_sum_digits hp_pos (b e) j, mod_pow_eq_sum_digits hp_pos (p ^ e * b e) (j + 1)]
        have hstep1 : ∑ u ∈ Finset.range j, (b e / p ^ u % p) * p ^ u =
            ∑ u ∈ (Finset.range j).filter (fun u => u + e ≤ j), (b e / p ^ u % p) * p ^ u := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnotf => ?_
          rw [Finset.mem_range] at hu
          have hgt : j < u + e := by
            by_contra hle
            exact hnotf (Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, by omega⟩)
          by_contra hnz
          have hdig_nz : b e / p ^ u % p ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
          apply hnot
          refine Finset.mem_biUnion.2 ⟨e, he, Finset.mem_biUnion.2 ⟨u, (mem_digitPositions_iff hp2 _ _).2 hdig_nz, ?_⟩⟩
          exact Finset.mem_Ioo.2 ⟨hu, hgt⟩
        rw [hstep1]
        have hstep2 : ∑ u ∈ (Finset.range j).filter (fun u => u + e ≤ j), (b e / p ^ u % p) * p ^ u ≤
            ∑ u ∈ (Finset.range j).filter (fun u => u + e ≤ j), (b e / p ^ u % p) * p ^ (u + e) :=
          Finset.sum_le_sum fun u _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp_pos (Nat.le_add_right u e))
        refine le_trans hstep2 ?_
        have hreidx : ∑ u ∈ (Finset.range j).filter (fun u => u + e ≤ j),
              (b e / p ^ u % p) * p ^ (u + e) =
            ∑ i ∈ ((Finset.range j).filter (fun u => u + e ≤ j)).image (· + e),
              ((p ^ e * b e) / p ^ i % p) * p ^ i := by
          rw [Finset.sum_image (fun x _ y _ hxy => Nat.add_right_cancel hxy)]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hdiv : (p ^ e * b e) / p ^ (u + e) = b e / p ^ u := by
            rw [add_comm u e, pow_add, Nat.mul_div_mul_left _ _ (Nat.pow_pos hp_pos)]
          rw [hdiv]
        rw [hreidx]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro i hi
        rcases Finset.mem_image.1 hi with ⟨u, hu, rfl⟩
        rw [Finset.mem_filter] at hu
        exact Finset.mem_range.2 (by omega)
      have hk_mod_le : k % p ^ j ≤ ∑ e ∈ Finset.range E, b e % p ^ j := by
        have hmod_le_sum : ∀ (T : Finset ℕ) (f : ℕ → ℕ),
            (∑ e ∈ T, f e) % p ^ j ≤ ∑ e ∈ T, f e % p ^ j := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp
          | @insert x T hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            have hadd : (f x + ∑ e ∈ T, f e) % p ^ j =
                (f x % p ^ j + (∑ e ∈ T, f e) % p ^ j) % p ^ j := Nat.add_mod _ _ _
            rw [hadd]
            exact le_trans (Nat.mod_le _ _) (Nat.add_le_add_left ih _)
        exact hmod_le_sum (Finset.range E) b
      have hc_succ : r % p ^ (j + 1) + ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ (j + 1) =
          d % p ^ (j + 1) := (hc_eq_zero_iff (j + 1)).1 hbad.2
      have hd_eq : d % p ^ (j + 1) = d % p ^ j := by
        rw [mod_pow_succ_eq hp_pos, hbad.1, zero_mul, add_zero]
      have hcontra : k % p ^ j ≤ d % p ^ j := by
        calc k % p ^ j ≤ ∑ e ∈ Finset.range E, b e % p ^ j := hk_mod_le
          _ ≤ ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ (j + 1) := Finset.sum_le_sum hbe_le
          _ ≤ r % p ^ (j + 1) + ∑ e ∈ Finset.range E, (p ^ e * b e) % p ^ (j + 1) := Nat.le_add_left _ _
          _ = d % p ^ j := by rw [hc_succ, hd_eq]
      omega
    have hcard_cover : cover.card ≤ ∑ e ∈ Finset.range E, (e - 1) * b e := by
      calc cover.card
          ≤ ∑ e ∈ Finset.range E,
              ((digitPositions p (b e)).biUnion fun u => Finset.Ioo u (u + e)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ e ∈ Finset.range E, ∑ u ∈ digitPositions p (b e), (Finset.Ioo u (u + e)).card :=
            Finset.sum_le_sum fun e _ => Finset.card_biUnion_le
        _ = ∑ e ∈ Finset.range E, (digitPositions p (b e)).card * (e - 1) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have hIoo : ∀ u : ℕ, (Finset.Ioo u (u + e)).card = e - 1 := by
              intro u
              rw [Nat.card_Ioo]
              omega
            simp [hIoo]
        _ ≤ ∑ e ∈ Finset.range E, (e - 1) * b e := by
            refine Finset.sum_le_sum fun e _ => ?_
            rw [mul_comm]
            refine Nat.mul_le_mul_left (e - 1) ?_
            have hle_ds : (digitPositions p (b e)).card ≤ digitSum p (b e) := by
              rw [digitSum_eq_sum_range, digitPositions, Finset.card_filter]
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs with h <;> omega
            have hds_le_b : digitSum p (b e) ≤ b e := by
              have hsum := eq_sum_digits_pow (b := p) (b e)
              rw [digitSum_eq_sum_range]
              calc ∑ m ∈ Finset.range (Nat.digits p (b e)).length, (Nat.digits p (b e)).getD m 0
                  ≤ ∑ m ∈ Finset.range (Nat.digits p (b e)).length,
                      (Nat.digits p (b e)).getD m 0 * p ^ m :=
                    Finset.sum_le_sum fun m _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos hp_pos)
                _ = b e := hsum.symm
            exact le_trans hle_ds hds_le_b
    refine le_trans (Finset.card_le_card hsub) (le_trans hcard_cover ?_)
    exact Finset.sum_le_sum fun e _ =>
      Nat.mul_le_mul_right (b e) (sub_one_le_geom_sum_sub hp2 e).2
  have hnz_pos : 1 ≤ nzDigits p (d + 1) := nzDigits_succ_pos hp2 d
  omega

/-- **Cycle-Term `p`-adic Valuation Bound**:
for every prime `p`, degree `d`, and cycle-type tuple `a : Fin d → Fin (d + 1)` with
`∑ (i + 1) a_i ≤ d` and `k = ∑ a_i`:
`v_p(d.choose k) + ∑ (a_i * v_p(i + 1) + v_p(a_i!)) ≤ primitiveFixedDivisorExp p d`. -/
theorem padicValNat_cycle_term_bound {p : ℕ} [hp : Fact p.Prime] (d : ℕ)
    (a : Fin d → Fin (d + 1)) (hn : ∑ i : Fin d, (i.1 + 1) * (a i).1 ≤ d) :
    padicValNat p (d.choose (∑ i : Fin d, (a i).1)) +
        ∑ i : Fin d, ((a i).1 * padicValNat p (i.1 + 1) + padicValNat p (a i).1.factorial) ≤
      primitiveFixedDivisorExp p d := by
  let E : ℕ := d + 1
  have hv_lt : ∀ i : Fin d, padicValNat p (i.1 + 1) < E := by
    intro i
    have hpow : p ^ padicValNat p (i.1 + 1) ∣ i.1 + 1 := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (i.1 + 1)
    have hle : p ^ padicValNat p (i.1 + 1) ≤ i.1 + 1 := Nat.le_of_dvd (Nat.succ_pos i.1) hpow
    have hlt2 : padicValNat p (i.1 + 1) < 2 ^ padicValNat p (i.1 + 1) := Nat.lt_two_pow_self
    have hpow2 : 2 ^ padicValNat p (i.1 + 1) ≤ p ^ padicValNat p (i.1 + 1) :=
      Nat.pow_le_pow_left hp.out.two_le _
    omega
  let b : ℕ → ℕ := fun e =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => padicValNat p (i.1 + 1) = e), (a i).1
  have hsum_b : ∑ e ∈ Finset.range E, b e = ∑ i : Fin d, (a i).1 := by
    dsimp only [b]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.2 (hv_lt i)) _
  have hsum_eb : ∑ e ∈ Finset.range E, e * b e = ∑ i : Fin d, (a i).1 * padicValNat p (i.1 + 1) := by
    dsimp only [b]
    have hcongr : ∑ e ∈ Finset.range E,
        e * ∑ i ∈ Finset.univ.filter (fun i : Fin d => padicValNat p (i.1 + 1) = e), (a i).1 =
        ∑ e ∈ Finset.range E,
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => padicValNat p (i.1 + 1) = e),
            (a i).1 * padicValNat p (i.1 + 1) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, mul_comm]
    rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.2 (hv_lt i)) _
  have hsum_peb : ∑ e ∈ Finset.range E, p ^ e * b e ≤ d := by
    dsimp only [b]
    calc ∑ e ∈ Finset.range E,
          p ^ e * ∑ i ∈ Finset.univ.filter (fun i : Fin d => padicValNat p (i.1 + 1) = e), (a i).1
        = ∑ e ∈ Finset.range E,
            ∑ i ∈ Finset.univ.filter (fun i : Fin d => padicValNat p (i.1 + 1) = e),
              p ^ padicValNat p (i.1 + 1) * (a i).1 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      _ = ∑ i : Fin d, p ^ padicValNat p (i.1 + 1) * (a i).1 :=
          Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.2 (hv_lt i)) _
      _ ≤ ∑ i : Fin d, (i.1 + 1) * (a i).1 := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
          apply Nat.le_of_dvd (Nat.succ_pos i.1)
          rw [Nat.padicValNat_def]
          exact pow_multiplicity_dvd p (i.1 + 1)
      _ ≤ d := hn
  have hsum_fac : ∑ i : Fin d, padicValNat p (a i).1.factorial ≤
      ∑ e ∈ Finset.range E, padicValNat p (b e).factorial := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin d => padicValNat p (i.1 + 1))
      (fun i _ => Finset.mem_range.2 (hv_lt i)) (fun i => padicValNat p (a i).1.factorial)]
    exact Finset.sum_le_sum fun e _ => sum_padicValNat_factorial_le _ (fun i => (a i).1)
  have hgrouped := padicValNat_grouped_cycle_bound (p := p) d E b hsum_peb
  dsimp only at hgrouped
  rw [hsum_b] at hgrouped
  rw [Finset.sum_add_distrib, ← hsum_eb]
  rw [Finset.sum_add_distrib] at hgrouped
  unfold primitiveFixedDivisorExp
  omega

/-- **`pLocalSubring` Integrality of Stirling–Binomial Ratios**:
for every prime `p`, degree `d`, and `k ≤ d`, `n ≤ d`:
`p ^ P_p(d) * s(n, k) / (d.choose k * n!) ∈ ℤ_(p)`. -/
theorem stirling_binom_mem_pLocalSubring {p : ℕ} [hp : Fact p.Prime] {d n k : ℕ}
    (hk : k ≤ d) (hn : n ≤ d) :
    ((p : ℚ) ^ primitiveFixedDivisorExp p d * (signedStirlingFirst n k : ℚ)) /
        ((d.choose k : ℚ) * (n.factorial : ℚ)) ∈ pLocalSubring p := by
  rw [signedStirlingFirst_eq_neg_one_pow_mul_unsigned]
  have hrew :
      ((p : ℚ) ^ primitiveFixedDivisorExp p d *
        (((-1 : ℤ) ^ (n - k) * (unsignedStirlingFirst n k : ℤ) : ℤ) : ℚ)) /
        ((d.choose k : ℚ) * (n.factorial : ℚ)) =
      ((-1 : ℚ) ^ (n - k)) *
        (((p : ℚ) ^ primitiveFixedDivisorExp p d / (d.choose k : ℚ)) *
          ((unsignedStirlingFirst n k : ℚ) / (n.factorial : ℚ))) := by
    push_cast
    ring
  rw [hrew]
  refine Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _) ?_
  rw [cauchy_cycle_index_stirling (N := d) hn, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have ha_spec := (Finset.mem_filter.1 ha).2
  let D : ℕ := d.choose k * ∏ i : Fin d, ((i.1 + 1) ^ (a i).1 * (a i).1.factorial)
  have hD_ne : D ≠ 0 := by
    refine mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos hk)) ?_
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero i.1)) (Nat.factorial_ne_zero _)
  have hterm_eq :
      (p : ℚ) ^ primitiveFixedDivisorExp p d / (d.choose k : ℚ) *
        ∏ i : Fin d, (1 : ℚ) / (((i.1 + 1) ^ (a i).1 * (a i).1.factorial : ℕ) : ℚ) =
      ((p ^ primitiveFixedDivisorExp p d : ℕ) : ℚ) / (D : ℚ) := by
    dsimp only [D]
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
    ring
  rw [hterm_eq]
  apply nat_div_mem_pLocalSubring_of_multiplicity hD_ne
  rw [← Nat.padicValNat_def, ← Nat.padicValNat_def, padicValNat_prime_pow']
  have hval_D : padicValNat p D =
      padicValNat p (d.choose k) +
        ∑ i : Fin d, ((a i).1 * padicValNat p (i.1 + 1) + padicValNat p (a i).1.factorial) := by
    dsimp only [D]
    have hprod_ne : (∏ i : Fin d, ((i.1 + 1) ^ (a i).1 * (a i).1.factorial)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ =>
        mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero i.1)) (Nat.factorial_ne_zero _)
    rw [padicValNat_mul' (Nat.ne_of_gt (Nat.choose_pos hk)) hprod_ne]
    congr 1
    have hprod_val : ∀ (S : Finset (Fin d)),
        padicValNat p (∏ i ∈ S, ((i.1 + 1) ^ (a i).1 * (a i).1.factorial)) =
          ∑ i ∈ S, ((a i).1 * padicValNat p (i.1 + 1) + padicValNat p (a i).1.factorial) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [padicValNat_one']
      | @insert x T hx ih =>
        have hne1 : (x.1 + 1) ^ (a x).1 * (a x).1.factorial ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero x.1)) (Nat.factorial_ne_zero _)
        have hne2 : (∏ i ∈ T, ((i.1 + 1) ^ (a i).1 * (a i).1.factorial)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ =>
            mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero i.1)) (Nat.factorial_ne_zero _)
        rw [Finset.prod_insert hx, Finset.sum_insert hx, padicValNat_mul' hne1 hne2, ih,
          padicValNat_mul' (pow_ne_zero _ (Nat.succ_ne_zero x.1)) (Nat.factorial_ne_zero _),
          padicValNat_pow']
    exact hprod_val Finset.univ
  rw [hval_D, ← ha_spec.2]
  exact padicValNat_cycle_term_bound d a (ha_spec.1.symm ▸ hn)

/-- Helper: a rational number belonging to `pLocalSubring p` for every prime `p` has denominator `1`. -/
lemma rat_den_eq_one_of_forall_pLocalSubring {q : ℚ}
    (h : ∀ p : ℕ, [Fact p.Prime] → q ∈ pLocalSubring p) : q.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  exact h p hdvd

/-- **Global Exact Divisibility**:
for all `k ≤ d` and `n ≤ d`, `(d.choose k * n!) ∣ D_prim^*(d) * s(n, k)` in `ℤ`. -/
theorem choose_mul_factorial_dvd_globalPrim_mul_stirling {d n k : ℕ} (hk : k ≤ d) (hn : n ≤ d) :
    ((d.choose k * n.factorial : ℕ) : ℤ) ∣
      (globalPrimBinomFixedDivisor d : ℤ) * signedStirlingFirst n k := by
  let q : ℚ :=
    ((globalPrimBinomFixedDivisor d : ℤ) * signedStirlingFirst n k : ℤ) /
      ((d.choose k * n.factorial : ℕ) : ℚ)
  have hq_loc : ∀ p : ℕ, [Fact p.Prime] → q ∈ pLocalSubring p := by
    intro p hp
    have hpow_dvd : p ^ primitiveFixedDivisorExp p d ∣ globalPrimBinomFixedDivisor d := by
      rw [← padicValNat_globalPrimBinomFixedDivisor (p := p) d, Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (globalPrimBinomFixedDivisor d)
    obtain ⟨m, hm⟩ := hpow_dvd
    have hq_eq : q = (m : ℚ) *
        (((p : ℚ) ^ primitiveFixedDivisorExp p d * (signedStirlingFirst n k : ℚ)) /
          ((d.choose k : ℚ) * (n.factorial : ℚ))) := by
      dsimp only [q]
      rw [hm]
      push_cast
      ring
    rw [hq_eq]
    exact Subring.mul_mem _ (natCast_mem (pLocalSubring p) m) (stirling_binom_mem_pLocalSubring hk hn)
  have hden1 : q.den = 1 := rat_den_eq_one_of_forall_pLocalSubring hq_loc
  refine ⟨q.num, ?_⟩
  have hch_ne : (d.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.choose_pos hk))
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hQ : (((globalPrimBinomFixedDivisor d : ℤ) * signedStirlingFirst n k : ℤ) : ℚ) =
      ((((d.choose k * n.factorial : ℕ) : ℤ) * q.num : ℤ) : ℚ) := by
    have hq_num : q = (q.num : ℚ) := by
      have := Rat.num_div_den q
      rw [hden1, Nat.cast_one, div_one] at this
      exact this.symm
    push_cast
    rw [← hq_num]
    dsimp only [q]
    push_cast
    field_simp [hch_ne, hfac_ne]
  exact Int.cast_injective hQ

/-- Exact integer Stirling–binomial coefficient `D_prim^*(d) * s(n, k) / (C(d, k) * n!)`. -/
noncomputable def stirlingBinomCoeff (d n k : ℕ) : ℤ :=
  ((globalPrimBinomFixedDivisor d : ℤ) * signedStirlingFirst n k) /
    ((d.choose k * n.factorial : ℕ) : ℤ)

lemma mul_stirlingBinomCoeff_eq {d n k : ℕ} (hk : k ≤ d) (hn : n ≤ d) :
    ((d.choose k * n.factorial : ℕ) : ℤ) * stirlingBinomCoeff d n k =
      (globalPrimBinomFixedDivisor d : ℤ) * signedStirlingFirst n k :=
  Int.mul_ediv_cancel' (choose_mul_factorial_dvd_globalPrim_mul_stirling hk hn)

lemma stirlingBinomCoeff_cast_rat {d n k : ℕ} (hk : k ≤ d) (hn : n ≤ d) :
    (stirlingBinomCoeff d n k : ℚ) =
      (globalPrimBinomFixedDivisor d : ℚ) * (signedStirlingFirst n k : ℚ) /
        ((d.choose k : ℚ) * (n.factorial : ℚ)) := by
  have hch_ne : (d.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.choose_pos hk))
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hmul : ((d.choose k : ℚ) * (n.factorial : ℚ)) * (stirlingBinomCoeff d n k : ℚ) =
      (globalPrimBinomFixedDivisor d : ℚ) * (signedStirlingFirst n k : ℚ) := by
    have hZ := mul_stirlingBinomCoeff_eq hk hn
    exact_mod_cast hZ
  field_simp [hch_ne, hfac_ne]
  linarith

/-- Explicit coefficients `c_k^* = L(d) * s(d, k) / C(d, k) ∈ ℤ` of the global extremal primitive
binomially constrained degree-`d` polynomial `F_d^*(X) = D_prim^*(d) * C(X, d)`. -/
noncomputable def primBinomExtremalCoeff (d k : ℕ) : ℤ :=
  stirlingBinomCoeff d d k

lemma choose_mul_primBinomExtremalCoeff {d k : ℕ} (hk : k ≤ d) :
    (d.choose k : ℤ) * primBinomExtremalCoeff d k =
      (stirlingBinomExcess d : ℤ) * signedStirlingFirst d k := by
  have h := mul_stirlingBinomCoeff_eq hk le_rfl
  unfold globalPrimBinomFixedDivisor at h
  unfold primBinomExtremalCoeff
  push_cast at h
  have hfac_ne : (d.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Nat.factorial_ne_zero d)
  have h2 : (d.factorial : ℤ) * ((d.choose k : ℤ) * stirlingBinomCoeff d d k) =
      (d.factorial : ℤ) * ((stirlingBinomExcess d : ℤ) * signedStirlingFirst d k) := by
    linarith
  exact mul_left_cancel₀ hfac_ne h2

/-- Leading coefficient of the global extremal primitive polynomial `F_d^*(X)`:
`primBinomExtremalCoeff d d = stirlingBinomExcess d`. -/
lemma primBinomExtremalCoeff_self (d : ℕ) :
    primBinomExtremalCoeff d d = (stirlingBinomExcess d : ℤ) := by
  have h := choose_mul_primBinomExtremalCoeff (d := d) (k := d) le_rfl
  rw [Nat.choose_self, Nat.cast_one, one_mul, signedStirlingFirst_self, mul_one] at h
  exact h

/-- The global extremal primitive polynomial `F_d^*(X)` has strictly nonzero leading coefficient
(exact degree `d` for all `d : ℕ`). -/
lemma primBinomExtremalCoeff_self_ne_zero (d : ℕ) :
    primBinomExtremalCoeff d d ≠ 0 := by
  rw [primBinomExtremalCoeff_self]
  exact Int.natCast_ne_zero.2 (Nat.ne_of_gt (stirlingBinomExcess_pos d))

/-- Explicit integral monomial-isolation weights `W_{j, a} ∈ ℤ` realizing
`∑_{a=0}^d W_{j, a} (U + a X)^d = D_prim^*(d) U^{d-j} X^j`. -/
noncomputable def monomialIsolatorWeight (d j a : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (d + 1),
    if a ≤ n then (-1 : ℤ) ^ (n - a) * (n.choose a : ℤ) * stirlingBinomCoeff d n j else 0

/-! ## Section 5: Explicit Lower-Bound Witness `k^*(p, d)` & Global Primitivity -/

/-- Auxiliary base-`p` digit-selector integer `y(p, d) = ∑_{i > v_p(d+1), d_i > 0} p^{i - 1}`. -/
def witnessY (p d : ℕ) : ℕ :=
  ∑ i ∈ (digitPositions p d).filter (fun i => padicValNat p (d + 1) < i), p ^ (i - 1)

/-- Explicit extremal index `k^*(p, d) = d - (p - 1) * y(p, d)`. -/
def witnessK (p d : ℕ) : ℕ :=
  d - (p - 1) * witnessY p d

/-- Base-`p` digits and digit sum of `witnessY p d` and `(p - 1) * witnessY p d`. -/
private lemma witnessY_digits_and_bounds {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    let t := padicValNat p (d + 1)
    let I := (digitPositions p d).filter (fun i => t < i)
    p * witnessY p d ≤ d ∧
    (∀ r : ℕ, witnessY p d / p ^ r % p = if r + 1 ∈ I then 1 else 0) ∧
    (∀ r : ℕ, (p * witnessY p d) / p ^ r % p = if r ∈ I then 1 else 0) ∧
    digitSum p (witnessY p d) = I.card ∧
    digitSum p ((p - 1) * witnessY p d) = (p - 1) * I.card := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  set t := padicValNat p (d + 1)
  set I := (digitPositions p d).filter (fun i => t < i)
  set L := (Nat.digits p d).length
  have hI_sub : I ⊆ Finset.range L := fun i hi =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
  have hI_pos : ∀ i ∈ I, 1 ≤ i := fun i hi => by
    have : t < i := (Finset.mem_filter.1 hi).2
    omega
  -- Write `witnessY p d = ∑ r < L, f_y r * p ^ r`
  let fy : ℕ → ℕ := fun r => if r + 1 ∈ I then 1 else 0
  have hfy_lt : ∀ r < L, fy r < p := fun r _ => by dsimp only [fy]; split_ifs <;> omega
  have hy_eq : witnessY p d = ∑ r ∈ Finset.range L, fy r * p ^ r := by
    unfold witnessY
    change ∑ i ∈ I, p ^ (i - 1) = _
    have hfilt : ∑ r ∈ Finset.range L, fy r * p ^ r =
        ∑ r ∈ (Finset.range L).filter (fun r => r + 1 ∈ I), p ^ r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by dsimp only [fy]; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < L := Finset.mem_range.1 (hI_sub hi)
      have hi1 : 1 ≤ i := hI_pos i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel hi1]⟩
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := hI_pos i₁ hi₁
      have h2 := hI_pos i₂ hi₂
      omega
    · intro r hr
      have hrI : r + 1 ∈ I := (Finset.mem_filter.1 hr).2
      exact ⟨r + 1, hrI, by omega⟩
    · intro i _; rfl
  -- Write `p * witnessY p d = ∑ i < L, f_py i * p ^ i`
  let fpy : ℕ → ℕ := fun i => if i ∈ I then 1 else 0
  have hfpy_lt : ∀ i < L, fpy i < p := fun i _ => by dsimp only [fpy]; split_ifs <;> omega
  have hpy_eq : p * witnessY p d = ∑ i ∈ Finset.range L, fpy i * p ^ i := by
    unfold witnessY
    change p * ∑ i ∈ I, p ^ (i - 1) = _
    rw [Finset.mul_sum]
    have hfilt : ∑ i ∈ Finset.range L, fpy i * p ^ i = ∑ i ∈ I, p ^ i := by
      have hsub : (Finset.range L).filter (fun i => i ∈ I) = I := by
        ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hI_sub h, h⟩⟩
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [fpy]; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := hI_pos i hi
    rw [← pow_succ', Nat.sub_add_cancel hi1]
  have hpy_le_d : p * witnessY p d ≤ d := by
    rw [hpy_eq]
    conv_rhs => rw [eq_sum_digits_pow (b := p) d]
    refine Finset.sum_le_sum fun i hi => ?_
    refine Nat.mul_le_mul_right (p ^ i) ?_
    dsimp only [fpy]
    split_ifs with hiI
    · have hnz : (Nat.digits p d).getD i 0 ≠ 0 :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hiI).1).2
      omega
    · exact Nat.zero_le _
  have hy_div : ∀ r : ℕ, witnessY p d / p ^ r % p = if r + 1 ∈ I then 1 else 0 := by
    intro r
    rw [hy_eq, sum_digits_div_pow_mod hp2 fy hfy_lt r]
    by_cases hrL : r < L
    · simp only [hrL, ↓reduceIte, fy]
    · simp only [hrL, ↓reduceIte]
      by_cases hrI : r + 1 ∈ I
      · exfalso
        have := Finset.mem_range.1 (hI_sub hrI)
        omega
      · simp [hrI]
  have hpy_div : ∀ r : ℕ, (p * witnessY p d) / p ^ r % p = if r ∈ I then 1 else 0 := by
    intro r
    rw [hpy_eq, sum_digits_div_pow_mod hp2 fpy hfpy_lt r]
    by_cases hrL : r < L
    · simp only [hrL, ↓reduceIte, fpy]
    · simp only [hrL, ↓reduceIte]
      by_cases hrI : r ∈ I
      · exfalso
        have := Finset.mem_range.1 (hI_sub hrI)
        omega
      · simp [hrI]
  -- Digit sum of `∑ r < L, c * fy r * p ^ r`
  have hds_scale : ∀ c : ℕ, c < p →
      digitSum p (c * witnessY p d) = c * I.card := by
    intro c hc
    have hmul_eq : c * witnessY p d = ∑ r ∈ Finset.range L, (c * fy r) * p ^ r := by
      rw [hy_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hcfy_lt : ∀ r < L, c * fy r < p := fun r _ => by
      dsimp only [fy]; split_ifs <;> simp [hc, hp_pos]
    have hsum_digit : digitSum p (c * witnessY p d) = ∑ r ∈ Finset.range L, c * fy r := by
      rw [hmul_eq, digitSum_eq_sum_range]
      set N := ∑ r ∈ Finset.range L, (c * fy r) * p ^ r
      have hlen_le : (Nat.digits p N).length ≤ L := by
        by_contra hgt
        push Not at hgt
        have hN_lt : N < p ^ L := by
          have hbd : ∀ m : ℕ, (∀ r < m, c * fy r < p) →
              ∑ r ∈ Finset.range m, (c * fy r) * p ^ r < p ^ m := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, pow_succ]
              have h1 := ih (fun r hr => hm r (Nat.lt_succ_of_lt hr))
              have h2 : c * fy m ≤ p - 1 := by have := hm m (Nat.lt_succ_self m); omega
              have h3 : (c * fy m) * p ^ m ≤ (p - 1) * p ^ m := Nat.mul_le_mul_right _ h2
              have h4 : (p - 1) * p ^ m + p ^ m = p ^ m * p := by
                have : (p - 1 + 1) * p ^ m = p * p ^ m := by rw [Nat.sub_add_cancel (by omega)]
                linarith
              omega
          exact hbd L hcfy_lt
        have hN_ne : N ≠ 0 := by
          intro h0; rw [h0] at hgt; simp at hgt
        have hN_ge : p ^ ((Nat.digits p N).length - 1) ≤ N := by
          have h1 := Nat.base_pow_length_digits_le p N (by omega) hN_ne
          have hpow : p ^ (Nat.digits p N).length = p * p ^ ((Nat.digits p N).length - 1) := by
            have hpos : 1 ≤ (Nat.digits p N).length := by omega
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow] at h1
          exact Nat.le_of_mul_le_mul_left h1 hp_pos
        have hpow_le : p ^ L ≤ p ^ ((Nat.digits p N).length - 1) :=
          Nat.pow_le_pow_right hp_pos (by omega)
        omega
      have hcongr : ∑ m ∈ Finset.range (Nat.digits p N).length, (Nat.digits p N).getD m 0 =
          ∑ m ∈ Finset.range (Nat.digits p N).length, N / p ^ m % p :=
        Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 N m
      rw [hcongr]
      have hsub : ∑ m ∈ Finset.range (Nat.digits p N).length, N / p ^ m % p =
          ∑ m ∈ Finset.range L, N / p ^ m % p := by
        refine Finset.sum_subset (Finset.range_mono hlen_le) fun m _ hm => ?_
        rw [Finset.mem_range] at hm; push Not at hm
        rw [div_pow_eq_zero_of_digits_length_le hp2 N m hm, Nat.zero_mod]
      rw [hsub]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [sum_digits_div_pow_mod hp2 (fun r => c * fy r) hcfy_lt m]
      simp [Finset.mem_range.1 hm]
    rw [hsum_digit, ← Finset.mul_sum]
    congr 1
    have hcard : ∑ r ∈ Finset.range L, fy r = ((Finset.range L).filter (fun r => r + 1 ∈ I)).card := by
      rw [Finset.card_filter]
    rw [hcard]
    refine Finset.card_bij (fun r _ => r + 1) ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.1 hr).2
    · intro r₁ _ r₂ _ h; omega
    · intro i hi
      have hi_lt : i < L := Finset.mem_range.1 (hI_sub hi)
      have hi1 : 1 ≤ i := hI_pos i hi
      exact ⟨i - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel hi1]⟩,
        Nat.sub_add_cancel hi1⟩
  refine ⟨hpy_le_d, hy_div, hpy_div, ?_, hds_scale (p - 1) (by omega)⟩
  simpa using hds_scale 1 (by omega)

lemma witnessK_le (p d : ℕ) : witnessK p d ≤ d := Nat.sub_le d _

/-- **Claim 5a**: `padicValNat p (d.choose (witnessK p d)) = nzDigits p (d + 1) - 1`. -/
theorem padicValNat_choose_witnessK {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    padicValNat p (d.choose (witnessK p d)) = nzDigits p (d + 1) - 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  set t := padicValNat p (d + 1)
  set I := (digitPositions p d).filter (fun i => t < i)
  set L := (Nat.digits p d).length
  obtain ⟨hpy_le_d, hy_div, hpy_div, hds_y, hds_py_sub⟩ := witnessY_digits_and_bounds (p := p) d
  obtain ⟨_, h_eq_t, _⟩ := digits_succ_structure (p := p) d
  have hsub_le_d : (p - 1) * witnessY p d ≤ d :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le p 1)) hpy_le_d
  have hd_sub_k : d - witnessK p d = (p - 1) * witnessY p d := by
    unfold witnessK; omega
  -- Construct digits of `k^* = (d - p * y) + y` explicitly and verify no carries
  let fk : ℕ → ℕ := fun r =>
    ((d / p ^ r % p) - (if r ∈ I then 1 else 0)) + (if r + 1 ∈ I then 1 else 0)
  have hfk_lt : ∀ r < L, fk r < p := by
    intro r _
    dsimp only [fk]
    have hd_lt : d / p ^ r % p < p := Nat.mod_lt _ hp_pos
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · have hnot : r + 1 ∉ I := by
        intro hmem
        have : t < r + 1 := (Finset.mem_filter.1 hmem).2
        omega
      simp only [hnot, ↓reduceIte, add_zero]
      omega
    · have hdt_lt : d / p ^ t % p < p - 1 := by
        have h1 : d / p ^ t % p + 1 = (d + 1) / p ^ t % p := h_eq_t.1
        have h2 : (d + 1) / p ^ t % p < p := Nat.mod_lt _ hp_pos
        omega
      split_ifs <;> omega
    · by_cases hdr : d / p ^ r % p = 0
      · simp only [hdr, Nat.zero_sub, zero_add]
        split_ifs <;> omega
      · have hrI : r ∈ I := Finset.mem_filter.2 ⟨(mem_digitPositions_iff hp2 d r).2 hdr, hgt⟩
        simp only [hrI, ↓reduceIte]
        split_ifs <;> omega
  have hk_eq_sum : witnessK p d = ∑ r ∈ Finset.range L, fk r * p ^ r := by
    have hI_sub : I ⊆ Finset.range L := fun i hi =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
    have hI_pos : ∀ i ∈ I, 1 ≤ i := fun i hi => by
      have : t < i := (Finset.mem_filter.1 hi).2; omega
    have hd_sum : d = ∑ r ∈ Finset.range L, (d / p ^ r % p) * p ^ r := by
      conv_lhs => rw [eq_sum_digits_pow (b := p) d]
      exact Finset.sum_congr rfl fun r _ => by rw [digits_getD_eq_div_mod hp2]
    have hpy_sum : p * witnessY p d = ∑ r ∈ Finset.range L, (if r ∈ I then 1 else 0) * p ^ r := by
      unfold witnessY
      change p * ∑ i ∈ I, p ^ (i - 1) = _
      rw [Finset.mul_sum]
      have hfilt : ∑ r ∈ Finset.range L, (if r ∈ I then 1 else 0) * p ^ r = ∑ i ∈ I, p ^ i := by
        have hsub : (Finset.range L).filter (fun i => i ∈ I) = I := by
          ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hI_sub h, h⟩⟩
        rw [← hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => by
          by_cases h : i ∈ I <;> simp [h, Finset.mem_range.1 hi]
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi => by
        rw [← pow_succ', Nat.sub_add_cancel (hI_pos i hi)]
    have hy_sum : witnessY p d = ∑ r ∈ Finset.range L, (if r + 1 ∈ I then 1 else 0) * p ^ r := by
      unfold witnessY
      change ∑ i ∈ I, p ^ (i - 1) = _
      have hfilt : ∑ r ∈ Finset.range L, (if r + 1 ∈ I then 1 else 0) * p ^ r =
          ∑ r ∈ (Finset.range L).filter (fun r => r + 1 ∈ I), p ^ r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have hi_lt : i < L := Finset.mem_range.1 (hI_sub hi)
        have hi1 : 1 ≤ i := hI_pos i hi
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel hi1]⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := hI_pos i₁ hi₁; have h2 := hI_pos i₂ hi₂; omega
      · intro r hr
        exact ⟨r + 1, (Finset.mem_filter.1 hr).2, by omega⟩
      · intro i _; rfl
    have hk_add : witnessK p d + p * witnessY p d = d + witnessY p d := by
      unfold witnessK
      have hpy : p * witnessY p d = (p - 1) * witnessY p d + witnessY p d := by
        have : (p - 1 + 1) * witnessY p d = p * witnessY p d := by rw [Nat.sub_add_cancel (by omega)]
        linarith
      omega
    have hsum_add : (∑ r ∈ Finset.range L, fk r * p ^ r) + p * witnessY p d = d + witnessY p d := by
      rw [hpy_sum, hy_sum]
      conv_rhs => rw [hd_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [fk]
      have hle : (if r ∈ I then 1 else 0) ≤ d / p ^ r % p := by
        split_ifs with hrI
        · have hnz := (mem_digitPositions_iff hp2 d r).1 (Finset.mem_filter.1 hrI).1
          omega
        · exact Nat.zero_le _
      rw [← add_mul, ← add_mul]
      congr 1
      omega
    omega
  -- Compute `digitSum p (witnessK p d) = digitSum p d`
  have hds_k : digitSum p (witnessK p d) = digitSum p d := by
    have hds_fk : digitSum p (witnessK p d) = ∑ r ∈ Finset.range L, fk r := by
      rw [hk_eq_sum, digitSum_eq_sum_range]
      set N := ∑ r ∈ Finset.range L, fk r * p ^ r
      have hlen_le : (Nat.digits p N).length ≤ L := by
        by_contra hgt
        push Not at hgt
        have hN_lt : N < p ^ L := by
          have hbd : ∀ m : ℕ, (∀ r < m, fk r < p) →
              ∑ r ∈ Finset.range m, fk r * p ^ r < p ^ m := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, pow_succ]
              have h1 := ih (fun r hr => hm r (Nat.lt_succ_of_lt hr))
              have h2 : fk m ≤ p - 1 := by have := hm m (Nat.lt_succ_self m); omega
              have h3 : fk m * p ^ m ≤ (p - 1) * p ^ m := Nat.mul_le_mul_right _ h2
              have h4 : (p - 1) * p ^ m + p ^ m = p ^ m * p := by
                have : (p - 1 + 1) * p ^ m = p * p ^ m := by rw [Nat.sub_add_cancel (by omega)]
                linarith
              omega
          exact hbd L hfk_lt
        have hN_ne : N ≠ 0 := by intro h0; rw [h0] at hgt; simp at hgt
        have hN_ge : p ^ ((Nat.digits p N).length - 1) ≤ N := by
          have h1 := Nat.base_pow_length_digits_le p N (by omega) hN_ne
          have hpow : p ^ (Nat.digits p N).length = p * p ^ ((Nat.digits p N).length - 1) := by
            have hpos : 1 ≤ (Nat.digits p N).length := by omega
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow] at h1
          exact Nat.le_of_mul_le_mul_left h1 hp_pos
        have hpow_le : p ^ L ≤ p ^ ((Nat.digits p N).length - 1) :=
          Nat.pow_le_pow_right hp_pos (by omega)
        omega
      have hcongr : ∑ m ∈ Finset.range (Nat.digits p N).length, (Nat.digits p N).getD m 0 =
          ∑ m ∈ Finset.range (Nat.digits p N).length, N / p ^ m % p :=
        Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 N m
      rw [hcongr]
      have hsub : ∑ m ∈ Finset.range (Nat.digits p N).length, N / p ^ m % p =
          ∑ m ∈ Finset.range L, N / p ^ m % p := by
        refine Finset.sum_subset (Finset.range_mono hlen_le) fun m _ hm => ?_
        rw [Finset.mem_range] at hm; push Not at hm
        rw [div_pow_eq_zero_of_digits_length_le hp2 N m hm, Nat.zero_mod]
      rw [hsub]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [sum_digits_div_pow_mod hp2 fk hfk_lt m]
      simp [Finset.mem_range.1 hm]
    rw [hds_fk]
    have hI_sub : I ⊆ Finset.range L := fun i hi =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
    have hI_pos : ∀ i ∈ I, 1 ≤ i := fun i hi => by
      have : t < i := (Finset.mem_filter.1 hi).2; omega
    have hsum1 : ∑ r ∈ Finset.range L, (if r ∈ I then 1 else 0) = I.card := by
      rw [← Finset.card_filter]
      congr 1
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hI_sub h, h⟩⟩
    have hsum2 : ∑ r ∈ Finset.range L, (if r + 1 ∈ I then 1 else 0) = I.card := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun r _ => r + 1) ?_ ?_ ?_
      · intro r hr; exact (Finset.mem_filter.1 hr).2
      · intro r₁ _ r₂ _ h; omega
      · intro i hi
        have hi_lt : i < L := Finset.mem_range.1 (hI_sub hi)
        have hi1 : 1 ≤ i := hI_pos i hi
        exact ⟨i - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel hi1]⟩,
          Nat.sub_add_cancel hi1⟩
    have hsum_d : digitSum p d = ∑ r ∈ Finset.range L, d / p ^ r % p := by
      rw [digitSum_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ => digits_getD_eq_div_mod hp2 d r
    have hadd : (∑ r ∈ Finset.range L, fk r) + ∑ r ∈ Finset.range L, (if r ∈ I then 1 else 0) =
        (∑ r ∈ Finset.range L, d / p ^ r % p) + ∑ r ∈ Finset.range L, (if r + 1 ∈ I then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [fk]
      have hle : (if r ∈ I then 1 else 0) ≤ d / p ^ r % p := by
        split_ifs with hrI
        · have hnz := (mem_digitPositions_iff hp2 d r).1 (Finset.mem_filter.1 hrI).1
          omega
        · exact Nat.zero_le _
      omega
    rw [hsum1, hsum2, ← hsum_d] at hadd
    omega
  -- Apply Legendre's formula to `C(d, k^*) * k^*! * (d - k^*)! = d!`
  have hch := Nat.choose_mul_factorial_mul_factorial (witnessK_le p d)
  have hch_ne : d.choose (witnessK p d) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (witnessK_le p d))
  have hv : padicValNat p (d.choose (witnessK p d)) + padicValNat p (witnessK p d).factorial +
      padicValNat p (d - witnessK p d).factorial = padicValNat p d.factorial := by
    rw [← hch, padicValNat_mul' (mul_ne_zero hch_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat_mul' hch_ne (Nat.factorial_ne_zero _)]
  have hleg_d := sub_one_mul_padicValNat_factorial_eq (p := p) d
  have hleg_k := sub_one_mul_padicValNat_factorial_eq (p := p) (witnessK p d)
  have hleg_dk := sub_one_mul_padicValNat_factorial_eq (p := p) (d - witnessK p d)
  rw [hd_sub_k, hds_py_sub] at hleg_dk
  rw [hds_k] at hleg_k
  have hds_le_gen : ∀ n : ℕ, digitSum p n ≤ n := by
    intro n
    have hsum := eq_sum_digits_pow (b := p) n
    rw [digitSum_eq_sum_range]
    calc ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0
        ≤ ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0 * p ^ m :=
          Finset.sum_le_sum fun m _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos hp_pos)
      _ = n := hsum.symm
  have hds_le_d : digitSum p d ≤ d := hds_le_gen d
  have hds_le_k : digitSum p d ≤ witnessK p d := hds_k ▸ hds_le_gen (witnessK p d)
  have hds_le_dk : (p - 1) * I.card ≤ (p - 1) * witnessY p d :=
    hds_py_sub ▸ hds_le_gen ((p - 1) * witnessY p d)
  have hmul : (p - 1) * padicValNat p (d.choose (witnessK p d)) = (p - 1) * I.card := by
    have h1 : (p - 1) * padicValNat p (d.choose (witnessK p d)) +
        (p - 1) * padicValNat p (witnessK p d).factorial +
        (p - 1) * padicValNat p (d - witnessK p d).factorial =
        (p - 1) * padicValNat p d.factorial := by
      rw [← mul_add, ← mul_add, hv]
    rw [hd_sub_k] at h1
    change (p - 1) * padicValNat p ((p - 1) * witnessY p d).factorial =
      (p - 1) * witnessY p d - (p - 1) * I.card at hleg_dk
    rw [hleg_d, hleg_k, hleg_dk] at h1
    have hwk : witnessK p d + (p - 1) * witnessY p d = d := by unfold witnessK; omega
    omega
  have heq_I : padicValNat p (d.choose (witnessK p d)) = I.card :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul
  rw [heq_I, ← nzDigits_succ_sub_one_eq]

/-- Helper: in `(ZMod p)[X]`, `∏ r < p, (X - C r) = X ^ p - X`. -/
private lemma prod_X_sub_range_zmod {p : ℕ} [hp : Fact p.Prime] :
    ∏ r ∈ Finset.range p, (Polynomial.X - Polynomial.C (r : ZMod p)) =
      Polynomial.X ^ p - Polynomial.X := by
  have hp_pos : 0 < p := hp.out.pos
  have hbij : ∏ r ∈ Finset.range p, (Polynomial.X - Polynomial.C (r : ZMod p)) =
      ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) := by
    refine Finset.prod_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := ZMod.val_natCast_of_lt (Finset.mem_range.1 hr₁)
      have h2 := ZMod.val_natCast_of_lt (Finset.mem_range.1 hr₂)
      have := congr_arg ZMod.val heq
      omega
    · intro a _
      exact ⟨a.val, Finset.mem_range.2 a.val_lt, ZMod.natCast_zmod_val a⟩
    · intro _ _; rfl
  rw [hbij]
  have hdvd_finset : ∀ (S : Finset (ZMod p)) (P : Polynomial (ZMod p)),
      (∀ a ∈ S, P.eval a = 0) → (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ∣ P := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro P _; simp
    | @insert a T ha ih =>
      intro P hP
      have ha0 : P.eval a = 0 := hP a (Finset.mem_insert_self a T)
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 ha0
      have hQ_roots : ∀ b ∈ T, Q.eval b = 0 := by
        intro b hb
        have hb0 : P.eval b = 0 := hP b (Finset.mem_insert_of_mem hb)
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hb0
        have hba : b - a ≠ 0 := sub_ne_zero.2 fun h => ha (h ▸ hb)
        exact (mul_eq_zero.1 hb0).resolve_left hba
      obtain ⟨R, hR⟩ := ih Q hQ_roots
      refine ⟨R, ?_⟩
      rw [Finset.prod_insert ha, hQ, hR]
      ring
  have hroots : ∀ a : ZMod p, (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval a = 0 := by
    intro a
    simp [ZMod.pow_card]
  obtain ⟨Q, hQ⟩ := hdvd_finset Finset.univ _ (fun a _ => hroots a)
  have hprod_monic : (∏ a : ZMod p, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hprod_deg : (∏ a : ZMod p, (Polynomial.X - Polynomial.C a)).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp [ZMod.card]
  have hXp_monic : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Monic := by
    have hlt : (Polynomial.X : Polynomial (ZMod p)).degree < (Polynomial.X ^ p : Polynomial (ZMod p)).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast hp.out.one_lt
    exact (Polynomial.monic_X_pow p).sub_of_left hlt
  have hXp_deg : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).natDegree = p := by
    have hlt : (Polynomial.X : Polynomial (ZMod p)).natDegree < (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hp.out.one_lt
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0; rw [hQ0, mul_zero] at hQ
    have := hXp_monic.ne_zero
    exact this hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree hQ
    rw [hXp_deg, Polynomial.natDegree_mul hprod_monic.ne_zero hQ_ne, hprod_deg] at hdeg
    omega
  have hQ_eq_C : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congr_arg Polynomial.leadingCoeff hQ
    rw [hXp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    rw [hQ_eq_C] at hQ_lc ⊢
    rw [Polynomial.leadingCoeff_C] at hQ_lc
    simp [hQ_lc]
  rw [hQ, hQ_one, mul_one]

/-- **Claim 5b**: `¬ p ∣ unsignedStirlingFirst d (witnessK p d)`. -/
theorem not_dvd_unsignedStirlingFirst_witnessK {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    ¬ p ∣ unsignedStirlingFirst d (witnessK p d) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  set y := witnessY p d
  set kStar := witnessK p d
  set q := d / p
  set δ := d % p
  obtain ⟨hpy_le_d, hy_div, _, _, _⟩ := witnessY_digits_and_bounds (p := p) d
  have hy_le_q : y ≤ q := (Nat.le_div_iff_mul_le hp_pos).2 (by rw [mul_comm]; exact hpy_le_d)
  have hd_eq : d = p * q + δ := (Nat.div_add_mod d p).symm
  have hδ_lt : δ < p := Nat.mod_lt d hp_pos
  -- Factor `(fallingPoly d).map (Int.castRingHom (ZMod p)) = (X ^ p - X) ^ q * R_δ`
  let Fp : Polynomial (ZMod p) := (fallingPoly d).map (Int.castRingHom (ZMod p))
  let Rδ : Polynomial (ZMod p) := ∏ r ∈ Finset.range δ, (Polynomial.X - Polynomial.C (r : ZMod p))
  have hFp_eq : Fp = (Polynomial.X ^ p - Polynomial.X) ^ q * Rδ := by
    have hmap : Fp = ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (i : ZMod p)) := by
      dsimp only [Fp]; unfold fallingPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hmap]
    conv_lhs => rw [hd_eq]
    rw [Finset.prod_range_add]
    congr 1
    · induction q with
      | zero => simp
      | succ m ih =>
        rw [mul_add_one, Finset.prod_range_add, ih, pow_succ]
        congr 1
        rw [← prod_X_sub_range_zmod]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hcast : ((p * m + r : ℕ) : ZMod p) = (r : ZMod p) := by
          push_cast; simp
        rw [hcast]
    · refine Finset.prod_congr rfl fun r _ => ?_
      have hcast : ((p * q + r : ℕ) : ZMod p) = (r : ZMod p) := by
        push_cast; simp
      rw [hcast]
  -- Expand `(X ^ p - X) ^ q * Rδ` and extract coefficient at `kStar`
  have hexp : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ^ q =
      ∑ u ∈ Finset.range (q + 1),
        Polynomial.C ((-1 : ZMod p) ^ u * (q.choose u : ZMod p)) *
          Polynomial.X ^ (p * (q - u) + u) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    have h1 : ((-1 : Polynomial (ZMod p)) ^ u) = Polynomial.C ((-1 : ZMod p) ^ u) := by simp
    have h2 : ((q.choose u : ℕ) : Polynomial (ZMod p)) = Polynomial.C (q.choose u : ZMod p) :=
      (Polynomial.C_eq_natCast _).symm
    rw [h1, h2]
    calc Polynomial.C ((-1 : ZMod p) ^ u) * Polynomial.X ^ u * Polynomial.X ^ (p * (q - u)) *
          Polynomial.C (q.choose u : ZMod p)
        = (Polynomial.C ((-1 : ZMod p) ^ u) * Polynomial.C (q.choose u : ZMod p)) *
          (Polynomial.X ^ (p * (q - u)) * Polynomial.X ^ u) := by ring
      _ = Polynomial.C ((-1 : ZMod p) ^ u * (q.choose u : ZMod p)) *
          Polynomial.X ^ (p * (q - u) + u) := by rw [← Polynomial.C_mul, ← pow_add]
  have hRδ_monic : Rδ.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _
  have hRδ_deg : Rδ.natDegree = δ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
    have h1 : ∀ r ∈ Finset.range δ, (Polynomial.X - Polynomial.C (r : ZMod p)).natDegree = 1 :=
      fun r _ => Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h1]
    simp
  have hRδ_coeff_top : Rδ.coeff δ = 1 := by
    rw [← hRδ_deg]; exact hRδ_monic.leadingCoeff
  have hRδ_coeff_zero : 1 ≤ δ → Rδ.coeff 0 = 0 := by
    intro hδ1
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [Rδ]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hδ1) (by simp)
  have hidx_y : p * (q - y) + y + δ = kStar := by
    have hk_def : kStar = d - (p - 1) * y := rfl
    have h1 : p * (q - y) + p * y = p * q := by rw [← mul_add, Nat.sub_add_cancel hy_le_q]
    have h2 : p * y = (p - 1) * y + y := by
      have : (p - 1 + 1) * y = p * y := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    have hsub : (p - 1) * y ≤ d := by
      have : p * y ≤ d := hpy_le_d
      omega
    omega
  have hFp_coeff : Fp.coeff kStar = (-1 : ZMod p) ^ y * (q.choose y : ZMod p) := by
    rw [hFp_eq, hexp, Finset.sum_mul]
    change (Polynomial.lcoeff (ZMod p) kStar) _ = _
    rw [map_sum]
    rw [Finset.sum_eq_single y]
    · simp only [Polynomial.lcoeff_apply, mul_assoc, Polynomial.coeff_C_mul]
      rw [← hidx_y, Polynomial.coeff_X_pow_mul']
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hRδ_coeff_top, mul_one]
    · intro u hu huy
      rw [Finset.mem_range] at hu
      simp only [Polynomial.lcoeff_apply, mul_assoc, Polynomial.coeff_C_mul]
      have hterm0 : (Polynomial.X ^ (p * (q - u) + u) * Rδ).coeff kStar = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · have hrel_u : p * (q - u) + u + (p - 1) * u = p * q := by
            have h1 : p * (q - u) + p * u = p * q := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
            have h2 : p * u = (p - 1) * u + u := by
              have : (p - 1 + 1) * u = p * u := by rw [Nat.sub_add_cancel (by omega)]
              linarith
            omega
          have hrel_y : p * (q - y) + y + (p - 1) * y = p * q := by
            have h1 : p * (q - y) + p * y = p * q := by rw [← mul_add, Nat.sub_add_cancel hy_le_q]
            have h2 : p * y = (p - 1) * y + y := by
              have : (p - 1 + 1) * y = p * y := by rw [Nat.sub_add_cancel (by omega)]
              linarith
            omega
          rcases lt_or_gt_of_ne huy with hlt | hgt
          · have hmul_step : (p - 1) * u + (p - 1) ≤ (p - 1) * y := by
              have : u + 1 ≤ y := hlt
              calc (p - 1) * u + (p - 1) = (p - 1) * (u + 1) := by ring
                _ ≤ (p - 1) * y := Nat.mul_le_mul_left _ this
            have hsub0 : kStar - (p * (q - u) + u) = 0 := by omega
            have hδ1 : 1 ≤ δ := by omega
            rw [hsub0]
            exact hRδ_coeff_zero hδ1
          · have hmul_step : (p - 1) * y + (p - 1) ≤ (p - 1) * u := by
              have : y + 1 ≤ u := hgt
              calc (p - 1) * y + (p - 1) = (p - 1) * (y + 1) := by ring
                _ ≤ (p - 1) * u := Nat.mul_le_mul_left _ this
            have hgt_deg : Rδ.natDegree < kStar - (p * (q - u) + u) := by
              rw [hRδ_deg]; omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt_deg
        · rfl
      rw [hterm0, mul_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  -- Show `¬ p ∣ q.choose y` by Lucas's theorem (`not_dvd_choose_iff_digits_le`)
  have hndvd_choose : ¬ p ∣ q.choose y := by
    rw [not_dvd_choose_iff_digits_le]
    intro r
    have hq_dig : q / p ^ r % p = d / p ^ (r + 1) % p := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hq_dig, hy_div r]
    split_ifs with hrI
    · have hnz := (mem_digitPositions_iff hp2 d (r + 1)).1 (Finset.mem_filter.1 hrI).1
      omega
    · exact Nat.zero_le _
  have hFp_ne : Fp.coeff kStar ≠ 0 := by
    rw [hFp_coeff]
    refine mul_ne_zero (pow_ne_zero y (by simp)) ?_
    intro h0
    exact hndvd_choose ((ZMod.natCast_eq_zero_iff (q.choose y) p).1 h0)
  intro hdvd
  apply hFp_ne
  have hcoeff_cast : Fp.coeff kStar = (signedStirlingFirst d kStar : ZMod p) := by
    dsimp only [Fp]; unfold signedStirlingFirst
    rw [Polynomial.coeff_map]; rfl
  rw [hcoeff_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [signedStirlingFirst_eq_neg_one_pow_mul_unsigned]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hdvd) _

/-- For EVERY prime `p`, the extremal coefficient `c^*_{k^*(p, d)}` is NOT divisible by `p`. -/
theorem not_dvd_primBinomExtremalCoeff_witnessK {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    ¬ ((p : ℤ) ∣ primBinomExtremalCoeff d (witnessK p d)) := by
  set k := witnessK p d
  have hk : k ≤ d := witnessK_le p d
  have hmul := choose_mul_primBinomExtremalCoeff hk
  have habs := congr_arg Int.natAbs hmul
  simp only [Int.natAbs_mul, Int.natAbs_natCast, signedStirlingFirst_natAbs] at habs
  have hst_ne : unsignedStirlingFirst d k ≠ 0 := fun h0 =>
    not_dvd_unsignedStirlingFirst_witnessK (p := p) d (h0 ▸ dvd_zero p)
  have hch_ne : d.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  have hL_ne : stirlingBinomExcess d ≠ 0 := Nat.ne_of_gt (stirlingBinomExcess_pos d)
  have hc_ne : (primBinomExtremalCoeff d k).natAbs ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at habs
    exact mul_ne_zero hL_ne hst_ne habs.symm
  have hval := congr_arg (padicValNat p) habs
  rw [padicValNat_mul' hch_ne hc_ne, padicValNat_mul' hL_ne hst_ne,
    padicValNat_choose_witnessK d, padicValNat_stirlingBinomExcess d] at hval
  have hst_val0 : padicValNat p (unsignedStirlingFirst d k) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (not_dvd_unsignedStirlingFirst_witnessK (p := p) d)
  have hc_val0 : padicValNat p (primBinomExtremalCoeff d k).natAbs = 0 := by omega
  intro hdvd
  have hdvd_nat : p ∣ (primBinomExtremalCoeff d k).natAbs := Int.natCast_dvd.1 hdvd
  have hge1 : 1 ≤ padicValNat p (primBinomExtremalCoeff d k).natAbs := by
    have h1 : padicValNat p p ≤ padicValNat p (primBinomExtremalCoeff d k).natAbs :=
      padicValNat_le_of_dvd' hc_ne hdvd_nat
    have hp1 : padicValNat p p = 1 := by
      simpa using padicValNat_prime_pow' (p := p) 1
    omega
  omega

/-- **Global Primitivity (Zero CRT)**: the explicit polynomial `c^*` has `gcd = 1`. -/
theorem gcd_primBinomExtremalCoeff_eq_one (d : ℕ) :
    (Finset.range (d + 1)).gcd (fun k => (primBinomExtremalCoeff d k).natAbs) = 1 := by
  set g := (Finset.range (d + 1)).gcd (fun k => (primBinomExtremalCoeff d k).natAbs)
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  have hk_mem : witnessK p d ∈ Finset.range (d + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (witnessK_le p d))
  have hg_dvd : g ∣ (primBinomExtremalCoeff d (witnessK p d)).natAbs :=
    Finset.gcd_dvd hk_mem
  have hp_dvd : p ∣ (primBinomExtremalCoeff d (witnessK p d)).natAbs := dvd_trans hdvd hg_dvd
  exact not_dvd_primBinomExtremalCoeff_witnessK (p := p) d (Int.natCast_dvd.2 hp_dvd)

/-- Elementary divisibility: `N! ∣ ∏_{i < N} (x - i)` for every `N : ℕ` and `x : ℤ`. -/
private lemma factorial_dvd_prod_int_sub (N : ℕ) (x : ℤ) :
    (N.factorial : ℤ) ∣ ∏ i ∈ Finset.range N, (x - (i : ℤ)) := by
  by_cases hx0 : 0 ≤ x
  · lift x to ℕ using hx0
    by_cases hlt : x < N
    · have h0 : ∏ i ∈ Finset.range N, ((x : ℤ) - (i : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 hlt) (sub_self _)
      rw [h0]; exact dvd_zero _
    · push Not at hlt
      have hdesc : ∀ m ≤ x, (∏ i ∈ Finset.range m, ((x : ℤ) - (i : ℤ))) = (x.descFactorial m : ℤ) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih (by omega), Nat.cast_mul,
            Nat.cast_sub (by omega), mul_comm]
      rw [hdesc N hlt, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      exact dvd_mul_right _ _
  · push Not at hx0
    let y : ℕ := (-x).toNat
    have hy : x = -(y : ℤ) := by omega
    have hprod : ∏ i ∈ Finset.range N, (x - (i : ℤ)) =
        (-1 : ℤ) ^ N * (((y + N - 1).descFactorial N : ℕ) : ℤ) := by
      have h1 : ∏ i ∈ Finset.range N, (x - (i : ℤ)) =
          (-1 : ℤ) ^ N * ∏ i ∈ Finset.range N, ((y + i : ℕ) : ℤ) := by
        have : ∏ i ∈ Finset.range N, (x - (i : ℤ)) =
            ∏ i ∈ Finset.range N, ((-1 : ℤ) * ((y + i : ℕ) : ℤ)) :=
          Finset.prod_congr rfl fun i _ => by rw [hy]; push_cast; ring
        rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [h1]
      congr 1
      have hdesc : ∀ m : ℕ, (∏ i ∈ Finset.range m, (y + i)) = (y + m - 1).descFactorial m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · rw [Finset.prod_range_succ, ih]
            have h1 : y + (m + 1) - 1 = (y + m - 1) + 1 := by omega
            have h2 : y + m = (y + m - 1) + 1 := by omega
            rw [h1, Nat.succ_descFactorial_succ, ← h2, mul_comm]
      rw [← hdesc N, Nat.cast_prod]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Exact universal divisibility of the explicit extremal primitive polynomial `F_{c^*}(x)`. -/
theorem globalPrimBinomFixedDivisor_dvd_eval_extremal (d : ℕ) (x : ℤ) :
    (globalPrimBinomFixedDivisor d : ℤ) ∣
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * primBinomExtremalCoeff d k * x ^ k := by
  have heval_fall : ∑ k ∈ Finset.range (d + 1), signedStirlingFirst d k * x ^ k =
      ∏ i ∈ Finset.range d, (x - (i : ℤ)) := by
    have hdeg : (fallingPoly d).natDegree ≤ d := fallingPoly_natDegree_le d
    have h1 := Polynomial.eval_eq_sum_range' (p := fallingPoly d) (n := d + 1) (Nat.lt_succ_of_le hdeg) x
    unfold signedStirlingFirst
    rw [← h1]
    unfold fallingPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hsum_eq : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * primBinomExtremalCoeff d k * x ^ k =
      (stirlingBinomExcess d : ℤ) * ∏ i ∈ Finset.range d, (x - (i : ℤ)) := by
    rw [← heval_fall, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [choose_mul_primBinomExtremalCoeff (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    ring
  rw [hsum_eq, globalPrimBinomFixedDivisor, Nat.cast_mul, mul_comm (d.factorial : ℤ)]
  exact mul_dvd_mul_left _ (factorial_dvd_prod_int_sub d x)

/-! ## Section 6: Monomial Isolators (`IsMonomialIsolator`) & Flagship Theorems A, B, C, D -/

/-- A degree-`d`, index-`j` monomial isolator with target `γ` over a commutative ring `R`:
`(d.choose k) * ∑ a ∈ A, w a * a ^ k = 0` for all `k ≤ d, k ≠ j`, and
`(d.choose j) * ∑ a ∈ A, w a * a ^ j = γ`. -/
def IsMonomialIsolator {R : Type*} [CommRing R] (d j : ℕ) (γ : R)
    (A : Finset R) (w : R → R) : Prop :=
  (∀ k ∈ Finset.range (d + 1), k ≠ j → (d.choose k : R) * ∑ a ∈ A, w a * a ^ k = 0) ∧
  (d.choose j : R) * ∑ a ∈ A, w a * a ^ j = γ

/-- Exact bridge to `DISC-0029` (`MathDiscovery.FrobeniusShiftAnnihilator.IsShiftAnnihilator`):
isolating the top monomial `j = d` coincides identically with being a degree-`d` shift-annihilator. -/
theorem isMonomialIsolator_self_iff_isShiftAnnihilator {R : Type*} [CommRing R]
    (d : ℕ) (γ : R) (A : Finset R) (w : R → R) :
    IsMonomialIsolator d d γ A w ↔ IsShiftAnnihilator d γ A w := by
  unfold IsMonomialIsolator IsShiftAnnihilator
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => h1 k (by omega) (by omega), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk hne => h1 k (by omega), h2⟩

private noncomputable def biMonom' (d k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d - k) + Finsupp.single 1 k

private lemma coeff_X0_add_C_mul_X1_pow' {R : Type*} [CommRing R] (a : R) (d : ℕ)
    (m : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d).coeff m =
      if m 0 + m 1 = d then (d.choose (m 1) : R) * a ^ (m 1) else 0 := by
  have h1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X (1 : Fin 2)) ^ d =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.C ((d.choose k : R) * a ^ k) *
          MvPolynomial.monomial (biMonom' d k) (1 : R) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (d - k) =
        MvPolynomial.monomial (Finsupp.single 0 (d - k)) 1 := MvPolynomial.X_pow_eq_monomial
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ k =
        MvPolynomial.monomial (Finsupp.single 1 k) 1 := MvPolynomial.X_pow_eq_monomial
    have hmon : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d - k)) (1 : R) *
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) k) (1 : R) =
        MvPolynomial.monomial (biMonom' d k) (1 : R) := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one, biMonom']
    rw [mul_pow, ← map_pow, hX0, hX1]
    calc MvPolynomial.C (a ^ k) * MvPolynomial.monomial (Finsupp.single 1 k) 1 *
          MvPolynomial.monomial (Finsupp.single 0 (d - k)) 1 * (d.choose k : MvPolynomial (Fin 2) R)
        = (MvPolynomial.C (a ^ k) * (d.choose k : MvPolynomial (Fin 2) R)) *
          (MvPolynomial.monomial (Finsupp.single 0 (d - k)) 1 *
            MvPolynomial.monomial (Finsupp.single 1 k) 1) := by ring
      _ = MvPolynomial.C ((d.choose k : R) * a ^ k) * MvPolynomial.monomial (biMonom' d k) 1 := by
          rw [hmon, MvPolynomial.C_mul, MvPolynomial.C_eq_natCast]; ring
  rw [h1, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · have hm1 : m 1 ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single (m 1)]
    · have hmeq : biMonom' d (m 1) = m := by
        ext i; fin_cases i
        · simp [biMonom']; omega
        · simp [biMonom']
      simp [hmeq]
    · intro k _ hkne
      have hne : biMonom' d k ≠ m := by
        intro heq; apply hkne
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simpa [biMonom'] using this
      simp [hne]
    · intro hnot; exact absurd hm1 hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hne : biMonom' d k ≠ m := by
      intro heq; apply hm
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [biMonom'] at h0 h1
      omega
    simp [hne]

/-- Bivariate `MvPolynomial (Fin 2) R` characterization of `IsMonomialIsolator`. -/
theorem isMonomialIsolator_iff_mvPolynomial {R : Type*} [CommRing R]
    {d j : ℕ} (hj : j ≤ d) (γ : R) (A : Finset R) (w : R → R) :
    IsMonomialIsolator d j γ A w ↔
      ∑ a ∈ A, MvPolynomial.C (w a) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d =
        MvPolynomial.C γ * MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j := by
  have hrhs_mon : MvPolynomial.C γ * MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j =
      MvPolynomial.C γ * MvPolynomial.monomial (biMonom' d j) (1 : R) := by
    rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, biMonom']
  rw [hrhs_mon]
  constructor
  · rintro ⟨h_off, h_diag⟩
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, coeff_X0_add_C_mul_X1_pow', MvPolynomial.coeff_monomial]
    by_cases hm : m 0 + m 1 = d
    · simp only [hm, ↓reduceIte]
      have hm1_mem : m 1 ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
      have hfactor : ∑ a ∈ A, w a * ((d.choose (m 1) : R) * a ^ m 1) =
          (d.choose (m 1) : R) * ∑ a ∈ A, w a * a ^ m 1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor]
      by_cases heq : biMonom' d j = m
      · have hm1j : m 1 = j := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simpa [biMonom'] using this.symm
        simp only [heq, ↓reduceIte, mul_one, hm1j, h_diag]
      · have hm1ne : m 1 ≠ j := by
          intro h1
          apply heq
          ext i; fin_cases i
          · simp [biMonom']; omega
          · simp [biMonom', h1]
        simp only [heq, ↓reduceIte, mul_zero]
        exact h_off (m 1) hm1_mem hm1ne
    · simp only [hm, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      have hne : biMonom' d j ≠ m := by
        intro heq; apply hm
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [biMonom'] at h0 h1
        omega
      simp [hne]
  · intro hpoly
    constructor
    · intro k hk hkj
      have hc := congr_arg (fun p : MvPolynomial (Fin 2) R => p.coeff (biMonom' d k)) hpoly
      rw [MvPolynomial.coeff_sum] at hc
      simp only [MvPolynomial.coeff_C_mul, coeff_X0_add_C_mul_X1_pow',
        MvPolynomial.coeff_monomial] at hc
      have hsum : biMonom' d k 0 + biMonom' d k 1 = d := by
        simp [biMonom']; have := Finset.mem_range.1 hk; omega
      have h1 : biMonom' d k 1 = k := by simp [biMonom']
      have hne : biMonom' d j ≠ biMonom' d k := by
        intro heq; apply hkj
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simpa [biMonom'] using this.symm
      rw [hsum] at hc
      simp only [↓reduceIte, h1, hne, mul_zero] at hc
      calc (d.choose k : R) * ∑ a ∈ A, w a * a ^ k
          = ∑ a ∈ A, w a * ((d.choose k : R) * a ^ k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := hc
    · have hc := congr_arg (fun p : MvPolynomial (Fin 2) R => p.coeff (biMonom' d j)) hpoly
      rw [MvPolynomial.coeff_sum] at hc
      simp only [MvPolynomial.coeff_C_mul, coeff_X0_add_C_mul_X1_pow',
        MvPolynomial.coeff_monomial] at hc
      have hsum : biMonom' d j 0 + biMonom' d j 1 = d := by simp [biMonom']; omega
      have h1 : biMonom' d j 1 = j := by simp [biMonom']
      rw [hsum] at hc
      simp only [↓reduceIte, h1, mul_one] at hc
      calc (d.choose j : R) * ∑ a ∈ A, w a * a ^ j
          = ∑ a ∈ A, w a * ((d.choose j : R) * a ^ j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = γ := hc

/-- Functorial pushforward of `IsMonomialIsolator` along any ring homomorphism `f : R →+* S`. -/
theorem IsMonomialIsolator.map {R S : Type*} [CommRing R] [CommRing S] [DecidableEq S]
    {d j : ℕ} {γ : R} {A : Finset R} {w : R → R} (h : IsMonomialIsolator d j γ A w) (f : R →+* S) :
    IsMonomialIsolator d j (f γ) (A.image f)
      (fun b => ∑ a ∈ A.filter (fun a => f a = b), f (w a)) := by
  have hsum : ∀ k : ℕ,
      ∑ b ∈ A.image f, (∑ a ∈ A.filter (fun a => f a = b), f (w a)) * b ^ k =
        f (∑ a ∈ A, w a * a ^ k) := by
    intro k
    rw [map_sum]
    have h1 : ∀ b ∈ A.image f,
        (∑ a ∈ A.filter (fun a => f a = b), f (w a)) * b ^ k =
          ∑ a ∈ A.filter (fun a => f a = b), f (w a * a ^ k) := by
      intro b _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_mul, map_pow, (Finset.mem_filter.1 ha).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha) _
  refine ⟨fun k hk hkj => ?_, ?_⟩
  · rw [hsum k]
    have := congr_arg f (h.1 k hk hkj)
    simpa [map_mul, map_natCast] using this
  · rw [hsum j]
    have := congr_arg f h.2
    simpa [map_mul, map_natCast] using this

/-- Pairing any `IsMonomialIsolator` with a binomially weighted polynomial isolates `c j * γ`. -/
lemma isMonomialIsolator_pair_binomPoly {R : Type*} [CommRing R] {d j : ℕ} (hj : j ≤ d)
    {γ : R} {A : Finset R} {w : R → R} (h : IsMonomialIsolator d j γ A w) (c : ℕ → R) :
    ∑ a ∈ A, w a * (∑ k ∈ Finset.range (d + 1), (d.choose k : R) * c k * a ^ k) = c j * γ := by
  have hswap :
      ∑ a ∈ A, w a * (∑ k ∈ Finset.range (d + 1), (d.choose k : R) * c k * a ^ k) =
      ∑ k ∈ Finset.range (d + 1), c k * ((d.choose k : R) * ∑ a ∈ A, w a * a ^ k) := by
    trans ∑ a ∈ A, ∑ k ∈ Finset.range (d + 1), c k * ((d.choose k : R) * (w a * a ^ k))
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap, Finset.sum_eq_single j]
  · rw [h.2]
  · intro k hk hkj
    rw [h.1 k hk hkj, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) hnot

/-- The explicit integral weights `monomialIsolatorWeight d j a` realize `IsMonomialIsolator`
over `ℤ` with exact target `globalPrimBinomFixedDivisor d`. -/
theorem monomialIsolatorWeight_isMonomialIsolator {d j : ℕ} (hj : j ≤ d) :
    IsMonomialIsolator d j (globalPrimBinomFixedDivisor d : ℤ)
      ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℤ))
      (fun x => monomialIsolatorWeight d j x.toNat) := by
  have hsum_Q : ∀ k ≤ d,
      (d.choose k : ℚ) * ∑ a ∈ Finset.range (d + 1), (monomialIsolatorWeight d j a : ℚ) * (a : ℚ) ^ k =
        if k = j then (globalPrimBinomFixedDivisor d : ℚ) else 0 := by
    intro k hk
    have hch_j_ne : (d.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.choose_pos hj))
    have hW_eq : ∀ a ∈ Finset.range (d + 1),
        (monomialIsolatorWeight d j a : ℚ) =
          ((globalPrimBinomFixedDivisor d : ℚ) / (d.choose j : ℚ)) *
            ∑ n ∈ Finset.range (d + 1),
              if a ≤ n then
                (-1 : ℚ) ^ (n - a) * (n.choose a : ℚ) *
                  ((signedStirlingFirst n j : ℚ) / (n.factorial : ℚ))
              else 0 := by
      intro a _
      unfold monomialIsolatorWeight
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      split_ifs with han
      · push_cast
        rw [stirlingBinomCoeff_cast_rat hj (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
        ring
      · simp
    calc (d.choose k : ℚ) * ∑ a ∈ Finset.range (d + 1), (monomialIsolatorWeight d j a : ℚ) * (a : ℚ) ^ k
        = (d.choose k : ℚ) * ((globalPrimBinomFixedDivisor d : ℚ) / (d.choose j : ℚ)) *
            ∑ a ∈ Finset.range (d + 1),
              (∑ n ∈ Finset.range (d + 1),
                if a ≤ n then
                  (-1 : ℚ) ^ (n - a) * (n.choose a : ℚ) *
                    ((signedStirlingFirst n j : ℚ) / (n.factorial : ℚ))
                else 0) * (a : ℚ) ^ k := by
          rw [mul_assoc (d.choose k : ℚ)]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [hW_eq a ha]; ring
      _ = (d.choose k : ℚ) * ((globalPrimBinomFixedDivisor d : ℚ) / (d.choose j : ℚ)) *
            (if k = j then 1 else 0) := by rw [rational_monomial_isolation_identity hk]
      _ = if k = j then (globalPrimBinomFixedDivisor d : ℚ) else 0 := by
          split_ifs with hkj
          · subst hkj; field_simp [hch_j_ne]
          · ring
  have hsum_Z : ∀ k ≤ d,
      (d.choose k : ℤ) *
          ∑ x ∈ (Finset.range (d + 1)).image (Nat.cast : ℕ → ℤ),
            monomialIsolatorWeight d j x.toNat * x ^ k =
        if k = j then (globalPrimBinomFixedDivisor d : ℤ) else 0 := by
    intro k hk
    rw [Finset.sum_image (fun a _ b _ hab => Nat.cast_injective hab)]
    apply Int.cast_injective (α := ℚ)
    have hQ := hsum_Q k hk
    push_cast
    convert hQ using 2
    refine Finset.sum_congr rfl fun a _ => by simp
  refine ⟨fun k hk hkj => ?_, ?_⟩
  · have h := hsum_Z k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    simpa [hkj] using h
  · simpa using hsum_Z j hj

/-- Explicit bivariate `MvPolynomial (Fin 2) ℤ` linear-power identity realized by
`monomialIsolatorWeight`. -/
theorem monomialIsolatorWeight_mvPolynomial {d j : ℕ} (hj : j ≤ d) :
    ∑ a ∈ Finset.range (d + 1),
        MvPolynomial.C (monomialIsolatorWeight d j a) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (a : ℤ) * MvPolynomial.X 1) ^ d =
      MvPolynomial.C (globalPrimBinomFixedDivisor d : ℤ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j := by
  have h := (isMonomialIsolator_iff_mvPolynomial hj _ _ _).1
    (monomialIsolatorWeight_isMonomialIsolator hj)
  rw [Finset.sum_image (fun a _ b _ hab => Nat.cast_injective hab)] at h
  simpa using h

/-- Direct evaluation pairing identity:
`∑_{a=0}^d W_{j, a} * F_c(a) = D_prim^*(d) * c j` for any `c : ℕ → ℤ` and `j ≤ d`. -/
theorem sum_monomialIsolatorWeight_mul_eval {d j : ℕ} (hj : j ≤ d) (c : ℕ → ℤ) :
    ∑ a ∈ Finset.range (d + 1),
        monomialIsolatorWeight d j a *
          (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (a : ℤ) ^ k) =
      (globalPrimBinomFixedDivisor d : ℤ) * c j := by
  have h := isMonomialIsolator_pair_binomPoly hj (monomialIsolatorWeight_isMonomialIsolator hj) c
  rw [Finset.sum_image (fun a _ b _ hab => Nat.cast_injective hab)] at h
  simpa [mul_comm] using h

/-- **Theorem A1 (Exact `p`-adic Primitive Binomially Constrained Fixed Divisor — ALL primes `p`,
ALL `d : ℕ`)**:
1. There exists an exact-degree-`d` (`c d ≠ 0`), globally primitive (`gcd = 1`) polynomial `F_c`
   whose values on all `x : ℤ` are divisible by `p ^ primitiveFixedDivisorExp p d`.
2. For EVERY `p`-primitive `c` (`∃ k ≤ d, ¬ p ∣ c k`), there exists `x ∈ {0, …, d}` where
   `p ^ (primitiveFixedDivisorExp p d + 1)` fails to divide `F_c(x)`. -/
theorem primBinomPoly_fixedDivisor_padic_exact {p d : ℕ} [hp : Fact p.Prime] :
    (∃ c : ℕ → ℤ,
      c d ≠ 0 ∧
      (Finset.range (d + 1)).gcd (fun k => (c k).natAbs) = 1 ∧
      ∀ x : ℤ, (p : ℤ) ^ primitiveFixedDivisorExp p d ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) ∧
    (∀ c : ℕ → ℤ, (∃ k ≤ d, ¬ ((p : ℤ) ∣ c k)) →
      ∃ x ∈ Finset.range (d + 1),
        ¬ ((p : ℤ) ^ (primitiveFixedDivisorExp p d + 1) ∣
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (x : ℤ) ^ k)) := by
  constructor
  · refine ⟨primBinomExtremalCoeff d, primBinomExtremalCoeff_self_ne_zero d,
      gcd_primBinomExtremalCoeff_eq_one d, fun x => ?_⟩
    have hpow_nat : p ^ primitiveFixedDivisorExp p d ∣ globalPrimBinomFixedDivisor d := by
      rw [← padicValNat_globalPrimBinomFixedDivisor (p := p) d, Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (globalPrimBinomFixedDivisor d)
    have hpow_int : (p : ℤ) ^ primitiveFixedDivisorExp p d ∣ (globalPrimBinomFixedDivisor d : ℤ) := by
      exact_mod_cast hpow_nat
    exact dvd_trans hpow_int (globalPrimBinomFixedDivisor_dvd_eval_extremal d x)
  · rintro c ⟨j, hj, hcj⟩
    by_contra hall
    push Not at hall
    have hdvd_sum : (p : ℤ) ^ (primitiveFixedDivisorExp p d + 1) ∣
        (globalPrimBinomFixedDivisor d : ℤ) * c j := by
      rw [← sum_monomialIsolatorWeight_mul_eval hj c]
      exact Finset.dvd_sum fun a ha => dvd_mul_of_dvd_right (hall a ha) _
    have hcop : IsCoprime ((p : ℤ) ^ (primitiveFixedDivisorExp p d + 1)) (c j) := by
      have hcop_p : IsCoprime (p : ℤ) (c j) := by
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
        exact hprimeZ.irreducible.coprime_iff_not_dvd.2 hcj
      exact hcop_p.pow_left
    have hdvd_D : (p : ℤ) ^ (primitiveFixedDivisorExp p d + 1) ∣ (globalPrimBinomFixedDivisor d : ℤ) :=
      hcop.dvd_of_dvd_mul_right hdvd_sum
    have hdvd_D_nat : p ^ (primitiveFixedDivisorExp p d + 1) ∣ globalPrimBinomFixedDivisor d := by
      exact_mod_cast hdvd_D
    have hle := padicValNat_le_of_dvd' (p := p) (Nat.ne_of_gt (globalPrimBinomFixedDivisor_pos d)) hdvd_D_nat
    rw [padicValNat_prime_pow' (p := p), padicValNat_globalPrimBinomFixedDivisor d] at hle
    omega

/-- **Theorem A2 (Global Simultaneous Primitive Fixed Divisor & Strong Divisibility Maximality)**:
1. The explicit exact-degree-`d` (`c^* d = L(d) ≠ 0`) globally primitive polynomial `c^*` achieves
   `D_prim^*(d) ∣ F_{c^*}(x)` for all `x : ℤ` simultaneously (with zero CRT!).
2. Every `D : ℕ` dividing all integer values of ANY primitive binomially constrained degree-`d`
   polynomial satisfies the strong divisibility maximality `D ∣ globalPrimBinomFixedDivisor d`. -/
theorem global_primBinomPoly_fixedDivisor_exact (d : ℕ) :
    (∃ c : ℕ → ℤ,
      c d ≠ 0 ∧
      (Finset.range (d + 1)).gcd (fun k => (c k).natAbs) = 1 ∧
      ∀ x : ℤ, (globalPrimBinomFixedDivisor d : ℤ) ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) ∧
    (∀ (D : ℕ) (c : ℕ → ℤ),
      (Finset.range (d + 1)).gcd (fun k => (c k).natAbs) = 1 →
      (∀ x : ℤ, (D : ℤ) ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) →
        D ∣ globalPrimBinomFixedDivisor d) := by
  refine ⟨⟨primBinomExtremalCoeff d, primBinomExtremalCoeff_self_ne_zero d,
      gcd_primBinomExtremalCoeff_eq_one d, globalPrimBinomFixedDivisor_dvd_eval_extremal d⟩, ?_⟩
  intro D c hgcd hdvd
  have hD_dvd_mul : ∀ j ∈ Finset.range (d + 1), D ∣ globalPrimBinomFixedDivisor d * (c j).natAbs := by
    intro j hj
    have hdvdZ : (D : ℤ) ∣ (globalPrimBinomFixedDivisor d : ℤ) * c j := by
      rw [← sum_monomialIsolatorWeight_mul_eval (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) c]
      exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (hdvd (a : ℤ)) _
    have habs := Int.natCast_dvd.1 hdvdZ
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using habs
  have hD_dvd_gcd : D ∣ (Finset.range (d + 1)).gcd (fun j => globalPrimBinomFixedDivisor d * (c j).natAbs) :=
    Finset.dvd_gcd hD_dvd_mul
  have hgcd_pull : (Finset.range (d + 1)).gcd (fun j => globalPrimBinomFixedDivisor d * (c j).natAbs) =
      globalPrimBinomFixedDivisor d * (Finset.range (d + 1)).gcd (fun j => (c j).natAbs) := by
    induction (Finset.range (d + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.gcd_insert, Finset.gcd_insert, ih]
      exact Nat.gcd_mul_left _ _ _
  rw [hgcd_pull, hgcd, mul_one] at hD_dvd_gcd
  exact hD_dvd_gcd

/-- **Theorem B (Integral Linear-Power Lattice Exponent)**:
An integer `N : ℤ` annihilates the quotient lattice `ℤ[U, X]_d / span_ℤ{(U + a X)^d : a ∈ ℤ}`
(i.e. every monomial `N * U^{d-j} X^j` lies in `span_ℤ{(U + a X)^d}`) if and only if
`(globalPrimBinomFixedDivisor d : ℤ) ∣ N`. -/
theorem linearPowerLattice_exponent_iff (d : ℕ) (N : ℤ) :
    (∀ j ≤ d, ∃ (A : Finset ℤ) (w : ℤ → ℤ),
      ∑ a ∈ A, MvPolynomial.C (w a) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d =
        MvPolynomial.C N * MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j) ↔
      (globalPrimBinomFixedDivisor d : ℤ) ∣ N := by
  constructor
  · intro hall
    have hD_dvd_mul : ∀ j ∈ Finset.range (d + 1),
        globalPrimBinomFixedDivisor d ∣ N.natAbs * (primBinomExtremalCoeff d j).natAbs := by
      intro j hj
      have hj_le : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      obtain ⟨A, w, hpoly⟩ := hall j hj_le
      have hiso := (isMonomialIsolator_iff_mvPolynomial hj_le N A w).2 hpoly
      have hpair := isMonomialIsolator_pair_binomPoly hj_le hiso (primBinomExtremalCoeff d)
      have hdvdZ : (globalPrimBinomFixedDivisor d : ℤ) ∣ primBinomExtremalCoeff d j * N := by
        rw [← hpair]
        exact Finset.dvd_sum fun a _ =>
          dvd_mul_of_dvd_right (globalPrimBinomFixedDivisor_dvd_eval_extremal d a) _
      have habs := Int.natCast_dvd.1 hdvdZ
      simpa [Int.natAbs_mul, mul_comm] using habs
    have hD_dvd_gcd : globalPrimBinomFixedDivisor d ∣
        (Finset.range (d + 1)).gcd (fun j => N.natAbs * (primBinomExtremalCoeff d j).natAbs) :=
      Finset.dvd_gcd hD_dvd_mul
    have hgcd_pull :
        (Finset.range (d + 1)).gcd (fun j => N.natAbs * (primBinomExtremalCoeff d j).natAbs) =
        N.natAbs * (Finset.range (d + 1)).gcd (fun j => (primBinomExtremalCoeff d j).natAbs) := by
      induction (Finset.range (d + 1)) using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.gcd_insert, Finset.gcd_insert, ih]
        exact Nat.gcd_mul_left _ _ _
    rw [hgcd_pull, gcd_primBinomExtremalCoeff_eq_one d, mul_one] at hD_dvd_gcd
    exact Int.natCast_dvd.2 hD_dvd_gcd
  · rintro ⟨q, rfl⟩ j hj
    refine ⟨(Finset.range (d + 1)).image (Nat.cast : ℕ → ℤ),
      fun x => q * monomialIsolatorWeight d j x.toNat, ?_⟩
    rw [Finset.sum_image (fun a _ b _ hab => Nat.cast_injective hab)]
    have hbase := monomialIsolatorWeight_mvPolynomial hj
    have hscale : ∑ a ∈ Finset.range (d + 1),
        MvPolynomial.C (q * monomialIsolatorWeight d j (a : ℤ).toNat) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (a : ℤ) * MvPolynomial.X 1) ^ d =
        MvPolynomial.C q * ∑ a ∈ Finset.range (d + 1),
          MvPolynomial.C (monomialIsolatorWeight d j a) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (a : ℤ) * MvPolynomial.X 1) ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Int.toNat_natCast, map_mul]
      ring
    rw [hscale, hbase, map_mul]
    ring

/-- **Theorem C (Exact Prime-Power Threshold for Simultaneous All-Monomial Isolation over `ZMod (p ^ m)`)**:
For EVERY prime `p`, EVERY `d : ℕ`, and EVERY `m : ℕ`, every monomial `U^{d-j} X^j` (`0 ≤ j ≤ d`)
can be isolated with a nonzero multiple `γ ≠ 0` over `ZMod (p ^ m)` if and only if
`primitiveFixedDivisorExp p d + 1 ≤ m`. -/
theorem exists_all_monomial_isolation_zmod_pow_iff {p d m : ℕ} [hp : Fact p.Prime] :
    (∀ j ≤ d, ∃ (γ : ZMod (p ^ m)) (A : Finset (ZMod (p ^ m)))
      (w : ZMod (p ^ m) → ZMod (p ^ m)), γ ≠ 0 ∧ IsMonomialIsolator d j γ A w) ↔
      primitiveFixedDivisorExp p d + 1 ≤ m := by
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    have hm_le : m ≤ primitiveFixedDivisorExp p d := by omega
    set k := witnessK p d
    have hk : k ≤ d := witnessK_le p d
    obtain ⟨γ, A, w, hγne, hiso⟩ := hall k hk
    have hpair := isMonomialIsolator_pair_binomPoly hk hiso
      (fun r => (primBinomExtremalCoeff d r : ZMod (p ^ m)))
    have hval0 : ∀ a : ZMod (p ^ m),
        ∑ r ∈ Finset.range (d + 1),
          (d.choose r : ZMod (p ^ m)) * (primBinomExtremalCoeff d r : ZMod (p ^ m)) * a ^ r = 0 := by
      intro a
      rcases ZMod.intCast_surjective a with ⟨x, rfl⟩
      have hcast :
          ∑ r ∈ Finset.range (d + 1),
            (d.choose r : ZMod (p ^ m)) * (primBinomExtremalCoeff d r : ZMod (p ^ m)) * (x : ZMod (p ^ m)) ^ r =
          ((∑ r ∈ Finset.range (d + 1), (d.choose r : ℤ) * primBinomExtremalCoeff d r * x ^ r : ℤ) :
            ZMod (p ^ m)) := by
        push_cast; rfl
      rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hpm_dvd_P : p ^ m ∣ p ^ primitiveFixedDivisorExp p d := pow_dvd_pow p hm_le
      have hP_dvd_D : p ^ primitiveFixedDivisorExp p d ∣ globalPrimBinomFixedDivisor d := by
        rw [← padicValNat_globalPrimBinomFixedDivisor (p := p) d, Nat.padicValNat_def]
        exact pow_multiplicity_dvd p (globalPrimBinomFixedDivisor d)
      have hpmZ : ((p ^ m : ℕ) : ℤ) ∣ (globalPrimBinomFixedDivisor d : ℤ) := by
        exact_mod_cast dvd_trans hpm_dvd_P hP_dvd_D
      exact dvd_trans hpmZ (globalPrimBinomFixedDivisor_dvd_eval_extremal d x)
    have hmul0 : (primBinomExtremalCoeff d k : ZMod (p ^ m)) * γ = 0 := by
      rw [← hpair]
      exact Finset.sum_eq_zero fun a _ => by rw [hval0 a, mul_zero]
    have hcop_nat : Nat.Coprime (primBinomExtremalCoeff d k).natAbs (p ^ m) :=
      (hp.out.coprime_iff_not_dvd.2 (fun hdvd =>
        not_dvd_primBinomExtremalCoeff_witnessK (p := p) d (Int.natCast_dvd.2 hdvd))).symm.pow_right m
    have hunit : IsUnit (primBinomExtremalCoeff d k : ZMod (p ^ m)) := by
      have hcopZ : IsCoprime (primBinomExtremalCoeff d k) ((p ^ m : ℕ) : ℤ) := by
        have h1 : IsCoprime ((primBinomExtremalCoeff d k).natAbs : ℤ) ((p ^ m : ℕ) : ℤ) :=
          hcop_nat.isCoprime
        rcases Int.natAbs_eq (primBinomExtremalCoeff d k) with hpos | hneg
        · rwa [← hpos] at h1
        · rw [hneg]; exact h1.neg_left
      rcases hcopZ with ⟨u, v, huv⟩
      refine isUnit_iff_exists_inv.2 ⟨(u : ZMod (p ^ m)), ?_⟩
      have hmod := congr_arg (Int.cast (R := ZMod (p ^ m))) huv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        add_zero, Int.cast_one] at hmod
      simpa [mul_comm] using hmod
    rcases isUnit_iff_exists_inv.1 hunit with ⟨inv, hinv⟩
    apply hγne
    calc γ = 1 * γ := (one_mul γ).symm
      _ = (inv * (primBinomExtremalCoeff d k : ZMod (p ^ m))) * γ := by rw [mul_comm inv, hinv]
      _ = inv * ((primBinomExtremalCoeff d k : ZMod (p ^ m)) * γ) := by rw [mul_assoc]
      _ = 0 := by rw [hmul0, mul_zero]
  · intro hm j hj
    have hiso := (monomialIsolatorWeight_isMonomialIsolator hj).map (Int.castRingHom (ZMod (p ^ m)))
    refine ⟨((globalPrimBinomFixedDivisor d : ℤ) : ZMod (p ^ m)), _, _, ?_, hiso⟩
    intro h0
    have hdvdZ : ((p ^ m : ℕ) : ℤ) ∣ (globalPrimBinomFixedDivisor d : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    have hdvd : p ^ m ∣ globalPrimBinomFixedDivisor d := by exact_mod_cast hdvdZ
    have hle := padicValNat_le_of_dvd' (p := p) (Nat.ne_of_gt (globalPrimBinomFixedDivisor_pos d)) hdvd
    rw [padicValNat_prime_pow' (p := p), padicValNat_globalPrimBinomFixedDivisor d] at hle
    omega

/-- Bivariate `MvPolynomial (Fin 2) (ZMod (p ^ m))` corollary of Theorem C. -/
theorem exists_all_mvPolynomial_monomial_isolation_zmod_pow_iff {p d m : ℕ} [hp : Fact p.Prime] :
    (∀ j ≤ d, ∃ (γ : ZMod (p ^ m)) (A : Finset (ZMod (p ^ m)))
      (w : ZMod (p ^ m) → ZMod (p ^ m)), γ ≠ 0 ∧
        ∑ a ∈ A, MvPolynomial.C (w a) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d =
          MvPolynomial.C γ * MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j) ↔
      primitiveFixedDivisorExp p d + 1 ≤ m := by
  rw [← exists_all_monomial_isolation_zmod_pow_iff (p := p) (d := d) (m := m)]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · obtain ⟨γ, A, w, hγ, hpoly⟩ := h j hj
    exact ⟨γ, A, w, hγ, (isMonomialIsolator_iff_mvPolynomial hj γ A w).2 hpoly⟩
  · obtain ⟨γ, A, w, hγ, hiso⟩ := h j hj
    exact ⟨γ, A, w, hγ, (isMonomialIsolator_iff_mvPolynomial hj γ A w).1 hiso⟩

/-- **Theorem D1 (Exact Stirling–Binomial `p`-adic Valuation Gap)**:
For every prime `p` and `d : ℕ`:
1. `p ^ v_p(C(d, k)) ∣ p ^ (nz_p(d + 1) - 1) * |s(d, k)|` for all `k ≤ d`.
2. Whenever `|s(d, k)| ≠ 0`, `v_p(C(d, k)) ≤ (nz_p(d + 1) - 1) + v_p(|s(d, k)|)`.
3. Exact equality is attained at `k = witnessK p d ≤ d`, where `v_p(|s(d, k)|) = 0` and
   `v_p(C(d, k)) = nz_p(d + 1) - 1`. -/
theorem stirling_binom_valuation_gap_exact {p d : ℕ} [hp : Fact p.Prime] :
    (∀ k ≤ d, p ^ padicValNat p (d.choose k) ∣
      p ^ (nzDigits p (d + 1) - 1) * unsignedStirlingFirst d k) ∧
    (∀ k ≤ d, unsignedStirlingFirst d k ≠ 0 →
      padicValNat p (d.choose k) ≤
        nzDigits p (d + 1) - 1 + padicValNat p (unsignedStirlingFirst d k)) ∧
    (∃ k ≤ d, unsignedStirlingFirst d k ≠ 0 ∧
      padicValNat p (unsignedStirlingFirst d k) = 0 ∧
      padicValNat p (d.choose k) = nzDigits p (d + 1) - 1) := by
  have hpart1 : ∀ k ≤ d, p ^ padicValNat p (d.choose k) ∣
      p ^ (nzDigits p (d + 1) - 1) * unsignedStirlingFirst d k := by
    intro k hk
    have hmul := choose_mul_primBinomExtremalCoeff hk
    have habs := congr_arg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_natCast, signedStirlingFirst_natAbs] at habs
    have hch_dvd : d.choose k ∣ stirlingBinomExcess d * unsignedStirlingFirst d k :=
      ⟨(primBinomExtremalCoeff d k).natAbs, habs.symm⟩
    have hpow_ch : p ^ padicValNat p (d.choose k) ∣ d.choose k := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (d.choose k)
    have hpow_dvd : p ^ padicValNat p (d.choose k) ∣
        stirlingBinomExcess d * unsignedStirlingFirst d k := dvd_trans hpow_ch hch_dvd
    have hL_pow : p ^ (nzDigits p (d + 1) - 1) ∣ stirlingBinomExcess d := by
      rw [← padicValNat_stirlingBinomExcess (p := p) d, Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (stirlingBinomExcess d)
    obtain ⟨u, hu⟩ := hL_pow
    have hu_ndvd : ¬ p ∣ u := by
      intro hpu
      have h1 : p ^ ((nzDigits p (d + 1) - 1) + 1) ∣ stirlingBinomExcess d := by
        rw [hu, pow_succ]; exact mul_dvd_mul_left _ hpu
      have hle := padicValNat_le_of_dvd' (p := p) (Nat.ne_of_gt (stirlingBinomExcess_pos d)) h1
      rw [padicValNat_prime_pow' (p := p), padicValNat_stirlingBinomExcess d] at hle
      omega
    have hcop : Nat.Coprime (p ^ padicValNat p (d.choose k)) u :=
      (hp.out.coprime_iff_not_dvd.2 hu_ndvd).pow_left _
    rw [hu, mul_assoc, mul_left_comm] at hpow_dvd
    exact hcop.dvd_of_dvd_mul_left hpow_dvd
  refine ⟨hpart1, ?_, ?_⟩
  · intro k hk hne
    have h1 := hpart1 k hk
    have hle := padicValNat_le_of_dvd' (p := p) (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hne) h1
    rw [padicValNat_prime_pow' (p := p), padicValNat_mul' (pow_ne_zero _ hp.out.ne_zero) hne,
      padicValNat_prime_pow' (p := p)] at hle
    exact hle
  · refine ⟨witnessK p d, witnessK_le p d, ?_, ?_, padicValNat_choose_witnessK d⟩
    · intro h0
      exact not_dvd_unsignedStirlingFirst_witnessK (p := p) d (h0 ▸ dvd_zero p)
    · rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd (not_dvd_unsignedStirlingFirst_witnessK (p := p) d)

/-- **Theorem D2 (Exact Stirling–Binomial LCM Formula — Companion to Farhi 2009)**:
`lcm_{k ≤ d} (C(d, k) / gcd(C(d, k), |s(d, k)|)) = ∏_{p ≤ d prime} p ^ (nz_p(d + 1) - 1)`. -/
theorem stirling_binom_lcm_eq (d : ℕ) :
    (Finset.range (d + 1)).lcm
        (fun k => d.choose k / Nat.gcd (d.choose k) (unsignedStirlingFirst d k)) =
      stirlingBinomExcess d := by
  set L_lcm := (Finset.range (d + 1)).lcm
    (fun k => d.choose k / Nat.gcd (d.choose k) (unsignedStirlingFirst d k))
  apply Nat.dvd_antisymm
  · -- `L_lcm ∣ stirlingBinomExcess d`
    refine Finset.lcm_dvd fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hmul := choose_mul_primBinomExtremalCoeff hk_le
    have habs := congr_arg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_natCast, signedStirlingFirst_natAbs] at habs
    have hch_dvd : d.choose k ∣ stirlingBinomExcess d * unsignedStirlingFirst d k :=
      ⟨(primBinomExtremalCoeff d k).natAbs, habs.symm⟩
    set g := Nat.gcd (d.choose k) (unsignedStirlingFirst d k)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hk_le)
    have hg1 : g ∣ d.choose k := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ unsignedStirlingFirst d k := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (d.choose k / g) (unsignedStirlingFirst d k / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hdiv_dvd : d.choose k / g ∣ stirlingBinomExcess d * (unsignedStirlingFirst d k / g) := by
      rcases hch_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (stirlingBinomExcess d * (unsignedStirlingFirst d k / g))
          = stirlingBinomExcess d * (g * (unsignedStirlingFirst d k / g)) := by ring
        _ = stirlingBinomExcess d * unsignedStirlingFirst d k := by rw [Nat.mul_div_cancel' hg2]
        _ = d.choose k * t := ht
        _ = g * (d.choose k / g) * t := by rw [Nat.mul_div_cancel' hg1]
        _ = g * (d.choose k / g * t) := by ring
    exact hcop.dvd_of_dvd_mul_right hdiv_dvd
  · -- `stirlingBinomExcess d ∣ L_lcm`
    unfold stirlingBinomExcess
    have hcop_pair : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
        (∀ p ∈ S, p ^ (nzDigits p (d + 1) - 1) ∣ L_lcm) →
        (∏ p ∈ S, p ^ (nzDigits p (d + 1) - 1)) ∣ L_lcm := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a T ha ih =>
        intro hpr hdvd_all
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a T)
        have h1 : a ^ (nzDigits a (d + 1) - 1) ∣ L_lcm := hdvd_all a (Finset.mem_insert_self a T)
        have h2 : (∏ p ∈ T, p ^ (nzDigits p (d + 1) - 1)) ∣ L_lcm :=
          ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
            (fun p hp => hdvd_all p (Finset.mem_insert_of_mem hp))
        have hcop_aT : Nat.Coprime (a ^ (nzDigits a (d + 1) - 1))
            (∏ p ∈ T, p ^ (nzDigits p (d + 1) - 1)) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hne : a ≠ p := fun heq => ha (heq ▸ hp)
          exact ((Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).2 hne).pow _ _
        exact hcop_aT.mul_dvd_of_dvd_of_dvd h1 h2
    refine hcop_pair _ (fun p hp => (Finset.mem_filter.1 hp).2) fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.1 hp).2
    have : Fact p.Prime := ⟨hp'⟩
    set k := witnessK p d
    have hk_mem : k ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (witnessK_le p d))
    have hpow_ch : p ^ (nzDigits p (d + 1) - 1) ∣ d.choose k := by
      rw [← padicValNat_choose_witnessK (p := p) d, Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (d.choose k)
    have hg_ndvd : ¬ p ∣ Nat.gcd (d.choose k) (unsignedStirlingFirst d k) := fun hdvd =>
      not_dvd_unsignedStirlingFirst_witnessK (p := p) d (dvd_trans hdvd (Nat.gcd_dvd_right _ _))
    have hcop_g : Nat.Coprime (p ^ (nzDigits p (d + 1) - 1))
        (Nat.gcd (d.choose k) (unsignedStirlingFirst d k)) :=
      (hp'.coprime_iff_not_dvd.2 hg_ndvd).pow_left _
    have hpow_quot : p ^ (nzDigits p (d + 1) - 1) ∣
        d.choose k / Nat.gcd (d.choose k) (unsignedStirlingFirst d k) := by
      have hmul_eq : Nat.gcd (d.choose k) (unsignedStirlingFirst d k) *
          (d.choose k / Nat.gcd (d.choose k) (unsignedStirlingFirst d k)) = d.choose k :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      rw [← hmul_eq] at hpow_ch
      exact hcop_g.dvd_of_dvd_mul_left hpow_ch
    exact dvd_trans hpow_quot (Finset.dvd_lcm hk_mem)

/-- **Theorem D1 (`Nat.stirlingFirst` form)**: Exact Stirling–binomial `p`-adic valuation gap
stated directly in terms of Mathlib's canonical `Nat.stirlingFirst`. -/
theorem nat_stirlingFirst_binom_valuation_gap_exact {p d : ℕ} [hp : Fact p.Prime] :
    (∀ k ≤ d, p ^ padicValNat p (d.choose k) ∣
      p ^ (nzDigits p (d + 1) - 1) * Nat.stirlingFirst d k) ∧
    (∀ k ≤ d, Nat.stirlingFirst d k ≠ 0 →
      padicValNat p (d.choose k) ≤
        nzDigits p (d + 1) - 1 + padicValNat p (Nat.stirlingFirst d k)) ∧
    (∃ k ≤ d, Nat.stirlingFirst d k ≠ 0 ∧
      padicValNat p (Nat.stirlingFirst d k) = 0 ∧
      padicValNat p (d.choose k) = nzDigits p (d + 1) - 1) := by
  simpa only [← unsignedStirlingFirst_eq_nat_stirlingFirst] using
    stirling_binom_valuation_gap_exact (p := p) (d := d)

/-- **Theorem D2 (`Nat.stirlingFirst` form)**: Exact Stirling–binomial LCM formula stated
directly in terms of Mathlib's canonical `Nat.stirlingFirst`. -/
theorem nat_stirlingFirst_binom_lcm_eq (d : ℕ) :
    (Finset.range (d + 1)).lcm
        (fun k => d.choose k / Nat.gcd (d.choose k) (Nat.stirlingFirst d k)) =
      stirlingBinomExcess d := by
  simpa only [← unsignedStirlingFirst_eq_nat_stirlingFirst] using stirling_binom_lcm_eq d

/-- **Comparison with Farhi (2009) — Binomial LCM Divisibility**:
`stirlingBinomExcess d ∣ lcm_{0 ≤ k ≤ d} C(d, k)` for every `d : ℕ`.
Strict divisibility occurs whenever `d + 1` has an internal zero base-`p` digit
(e.g., `stirlingBinomExcess 4 = 6 < 12 = lcm_{k ≤ 4} C(4, k)`). -/
theorem stirlingBinomExcess_dvd_lcm_choose (d : ℕ) :
    stirlingBinomExcess d ∣ (Finset.range (d + 1)).lcm (fun k => d.choose k) := by
  rw [← stirling_binom_lcm_eq d]
  refine Finset.lcm_dvd fun k hk => ?_
  exact dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (Finset.dvd_lcm hk)

/-- **Comparison with Farhi (2009) — Weighted `k * C(d, k)` LCM Divisibility**:
`stirlingBinomExcess d ∣ lcm_{1 ≤ k ≤ d} (k * C(d, k))` for every `d : ℕ`. -/
theorem stirlingBinomExcess_dvd_farhi_lcm (d : ℕ) :
    stirlingBinomExcess d ∣ (Finset.Icc 1 d).lcm (fun k => k * d.choose k) := by
  rw [← stirling_binom_lcm_eq d]
  refine Finset.lcm_dvd fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hk_mem : k ∈ Finset.Icc 1 d :=
      Finset.mem_Icc.2 ⟨hk_pos, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩
    exact dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      (dvd_trans (dvd_mul_left (d.choose k) k) (Finset.dvd_lcm hk_mem))

/-! ## Section 7: Theorem E — Monic–Pólya–Primitive Sandwich & Global Strict Separation -/

/-- Exact base-`p` digits of `a * p ^ t - 1` for `1 ≤ a < p`. -/
private lemma digits_mul_pow_sub_one {p : ℕ} (hp : 2 ≤ p) {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    ∀ t : ℕ, Nat.digits p (a * p ^ t - 1) =
      List.replicate t (p - 1) ++ (if a = 1 then [] else [a - 1]) := by
  intro t
  induction t with
  | zero =>
    simp only [pow_zero, mul_one, List.replicate_zero, List.nil_append]
    by_cases ha : a = 1
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      exact Nat.digits_of_lt p (a - 1) (by omega) (by omega)
  | succ t ih =>
    have hpos : 0 < a * p ^ (t + 1) - 1 := by
      have h2 : 2 ≤ p ^ (t + 1) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2a : 2 ≤ a * p ^ (t + 1) := le_trans h2 (Nat.le_mul_of_pos_left _ ha1)
      omega
    have hpt_pos : 1 ≤ a * p ^ t := Nat.mul_pos ha1 (Nat.pow_pos (by omega))
    have hrw : a * p ^ (t + 1) - 1 = p * (a * p ^ t - 1) + (p - 1) := by
      rw [pow_succ']
      have h1 : p * (a * p ^ t) = p * (a * p ^ t - 1) + p := by
        calc p * (a * p ^ t) = p * (a * p ^ t - 1 + 1) := by rw [Nat.sub_add_cancel hpt_pos]
          _ = p * (a * p ^ t - 1) + p := by ring
      have h2 : a * (p * p ^ t) = p * (a * p ^ t) := by ring
      omega
    rw [Nat.digits_def' (by omega) hpos, hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p),
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero, ih]
    simp [List.replicate_succ]

/-- Explicit `excessRadixSum` for `d = a * p ^ t - 1` (`1 ≤ a < p`, `1 ≤ t`):
`excessRadixSum p (a * p ^ t - 1) = a * p ^ (t - 1) - 1`. -/
private lemma excessRadixSum_mul_pow_sub_one {p : ℕ} (hp : 2 ≤ p) {a t : ℕ}
    (ha1 : 1 ≤ a) (hap : a < p) (ht : 1 ≤ t) :
    excessRadixSum p (a * p ^ t - 1) = a * p ^ (t - 1) - 1 := by
  have hdig := digits_mul_pow_sub_one hp ha1 hap t
  set d := a * p ^ t - 1
  have hds : digitSum p d = t * (p - 1) + (a - 1) := by
    unfold digitSum
    rw [hdig, List.sum_append, List.sum_replicate, smul_eq_mul]
    by_cases ha : a = 1
    · simp [ha]
    · simp [ha]
  have htake_idx : digitSum p d - (p - 1) = (t - 1) * (p - 1) + (a - 1) := by
    rw [hds]
    have hmul : t * (p - 1) = (t - 1) * (p - 1) + (p - 1) := by
      calc t * (p - 1) = (t - 1 + 1) * (p - 1) := by rw [Nat.sub_add_cancel ht]
        _ = (t - 1) * (p - 1) + (p - 1) := by ring
    omega
  -- Helper for `((List.replicate m (p - 1)).zipIdx s).flatMap ...`
  have hrep_len : ∀ (m s : ℕ),
      (((List.replicate m (p - 1)).zipIdx s).flatMap fun x => List.replicate x.1 (p ^ x.2)).length =
        m * (p - 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro s
      rw [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons, List.length_append,
        List.length_replicate, ih (s + 1)]
      ring
  have hrep_sum : ∀ (m s : ℕ),
      (((List.replicate m (p - 1)).zipIdx s).flatMap fun x => List.replicate x.1 (p ^ x.2)).sum =
        p ^ s * (p ^ m - 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro s
      rw [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons, List.sum_append,
        List.sum_replicate, smul_eq_mul, ih (s + 1)]
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2, (by omega : 1 ≤ p)]
      rw [pow_succ, pow_succ]
      ring
  have hlist : radixExpansionList p d =
      (((List.replicate (t - 1) (p - 1)).zipIdx 0).flatMap fun x => List.replicate x.1 (p ^ x.2)) ++
        (List.replicate (p - 1) (p ^ (t - 1)) ++ List.replicate (a - 1) (p ^ t)) := by
    unfold radixExpansionList
    rw [hdig]
    have ht_split : List.replicate t (p - 1) = List.replicate (t - 1) (p - 1) ++ [p - 1] := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, List.replicate_add, List.replicate_one]
    rw [ht_split, List.append_assoc, List.zipIdx_append, List.flatMap_append, List.length_replicate,
      zero_add]
    congr 1
    rw [List.singleton_append, List.zipIdx_cons, List.flatMap_cons]
    congr 1
    by_cases ha : a = 1
    · simp [ha]
    · simp [ha, Nat.sub_add_cancel ht]
  unfold excessRadixSum
  rw [htake_idx, hlist, List.take_append, hrep_len (t - 1) 0]
  have hle1 : (t - 1) * (p - 1) ≤ (t - 1) * (p - 1) + (a - 1) := Nat.le_add_right _ _
  rw [List.take_of_length_le (by rw [hrep_len]; exact hle1),
    Nat.add_sub_cancel_left, List.take_append, List.length_replicate]
  have hle2 : a - 1 ≤ p - 1 := by omega
  rw [List.take_replicate, min_eq_left hle2, Nat.sub_eq_zero_of_le hle2, List.take_zero,
    List.append_nil, List.sum_append, hrep_sum (t - 1) 0, List.sum_replicate, smul_eq_mul,
    pow_zero, one_mul]
  have h1 : 1 ≤ p ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ a * p ^ (t - 1) := Nat.mul_pos ha1 h1
  zify [h1, h2, ha1]
  ring

/-- Helper: if `p * (r + 1) ≤ d`, then `v_p((p * r)!) < v_p(d!)`. -/
private lemma padicValNat_factorial_lt_of_mul_succ_le {p r d : ℕ} [hp : Fact p.Prime]
    (h : p * (r + 1) ≤ d) :
    padicValNat p (p * r).factorial < padicValNat p d.factorial := by
  have hdvd1 : (p * r).factorial * (p * (r + 1)) ∣ (p * (r + 1)).factorial := by
    have hstep : p * (r + 1) = (p * (r + 1) - 1) + 1 := by
      have : 1 ≤ p * (r + 1) := Nat.mul_pos hp.out.pos (Nat.succ_pos r)
      omega
    have hle : p * r ≤ p * (r + 1) - 1 := by
      have : p * (r + 1) = p * r + p := by ring
      have := hp.out.two_le
      omega
    have hfac1 : (p * r).factorial ∣ (p * (r + 1) - 1).factorial := Nat.factorial_dvd_factorial hle
    have hfac2 : (p * (r + 1)).factorial = p * (r + 1) * (p * (r + 1) - 1).factorial := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep]
    rw [hfac2, mul_comm (p * (r + 1))]
    exact mul_dvd_mul_right hfac1 (p * (r + 1))
  have hdvd : (p * r).factorial * p ∣ d.factorial :=
    dvd_trans (mul_dvd_mul_left _ (dvd_mul_right p (r + 1)))
      (dvd_trans hdvd1 (Nat.factorial_dvd_factorial h))
  have hle := padicValNat_le_of_dvd' (p := p) (Nat.factorial_ne_zero d) hdvd
  rw [padicValNat_mul' (Nat.factorial_ne_zero _) hp.out.ne_zero] at hle
  have hp1 : padicValNat p p = 1 := by simpa using padicValNat_prime_pow' (p := p) 1
  omega

/-- Helper: `nzDigits p (d + 1) = 1` implies `d + 1 = a * p ^ t` with `1 ≤ a < p` and
`t = padicValNat p (d + 1)`. -/
private lemma eq_mul_pow_of_nzDigits_eq_one {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (hnz : nzDigits p (d + 1) = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ d + 1 = a * p ^ padicValNat p (d + 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  set t := padicValNat p (d + 1)
  have hcard0 : ((digitPositions p d).filter (fun i => t < i)).card = 0 := by
    rw [← nzDigits_succ_sub_one_eq, hnz]
  have hempty : (digitPositions p d).filter (fun i => t < i) = ∅ :=
    Finset.card_eq_zero.1 hcard0
  have hpt_dvd : p ^ t ∣ d + 1 := by
    rw [show t = multiplicity p (d + 1) from Nat.padicValNat_def]
    exact pow_multiplicity_dvd p (d + 1)
  obtain ⟨a, ha⟩ := hpt_dvd
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at ha
    exact Nat.succ_ne_zero d ha
  have ha_lt : a < p := by
    by_contra hge
    push Not at hge
    have ha_div_pos : 0 < a / p := Nat.div_pos hge hp_pos
    have hnz_div : 1 ≤ nzDigits p (a / p) := nzDigits_pos_of_pos hp2 ha_div_pos
    rw [nzDigits_eq_card_digitPositions] at hnz_div
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hnz_div
    have hj_ne : (a / p) / p ^ j % p ≠ 0 := (mem_digitPositions_iff hp2 _ _).1 hj
    have hsucc_dig : (d + 1) / p ^ (t + 1 + j) % p = (a / p) / p ^ j % p := by
      have hpow : p ^ (t + 1 + j) = p ^ t * (p * p ^ j) := by
        rw [pow_add, pow_add, pow_one, mul_assoc]
      rw [hpow, ← Nat.div_div_eq_div_mul, ha, Nat.mul_div_cancel_left _ (Nat.pow_pos hp_pos),
        Nat.div_div_eq_div_mul]
    obtain ⟨_, _, h_gt⟩ := digits_succ_structure (p := p) d
    have hd_ne : d / p ^ (t + 1 + j) % p ≠ 0 := by
      rw [← h_gt (t + 1 + j) (by omega), hsucc_dig]
      exact hj_ne
    have hmem : t + 1 + j ∈ (digitPositions p d).filter (fun i => t < i) :=
      Finset.mem_filter.2 ⟨(mem_digitPositions_iff hp2 d _).2 hd_ne, by omega⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  exact ⟨a, ha_pos, ha_lt, by rw [ha, mul_comm]⟩

/-- Helper: `digitSum p n ≤ n` for any base `p ≥ 2`. -/
private lemma digitSum_le_self {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : digitSum p n ≤ n := by
  have h1 := eq_sum_digits_pow (b := p) n
  rw [digitSum_eq_sum_range]
  calc ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0
      ≤ ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0 * p ^ m :=
        Finset.sum_le_sum fun m _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    _ = n := h1.symm

/-- Helper: any pure prime-power multiple `c * p ^ k` (`1 ≤ c < p`) has exactly one nonzero
base-`p` digit. -/
private lemma nzDigits_mul_pow {p c : ℕ} (hp : 2 ≤ p) (hc1 : 1 ≤ c) (hcp : c < p) (k : ℕ) :
    nzDigits p (c * p ^ k) = 1 := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one]
    unfold nzDigits
    rw [Nat.digits_of_lt p c (by omega) hcp]
    simp [Nat.ne_of_gt hc1]
  | succ k ih =>
    unfold nzDigits at ih ⊢
    have hpos : 0 < c * p ^ (k + 1) := Nat.mul_pos hc1 (Nat.pow_pos (by omega))
    have hmul : c * p ^ (k + 1) = p * (c * p ^ k) := by rw [pow_succ']; ring
    rw [Nat.digits_def' (by omega) hpos, hmul, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by omega)]
    simpa [List.filter_cons] using ih

/-- Exact characterization of `nzDigits p (d + 1) = 1`: `d + 1` has a single nonzero base-`p`
digit iff `d + 1 = c * p ^ k` is a pure prime-power multiple with `1 ≤ c < p`. -/
theorem nzDigits_succ_eq_one_iff_exists_mul_pow {p d : ℕ} [hp : Fact p.Prime] :
    nzDigits p (d + 1) = 1 ↔ ∃ c k : ℕ, 1 ≤ c ∧ c < p ∧ d + 1 = c * p ^ k := by
  constructor
  · intro hnz
    obtain ⟨c, hc1, hcp, hEq⟩ := eq_mul_pow_of_nzDigits_eq_one (p := p) hnz
    exact ⟨c, padicValNat p (d + 1), hc1, hcp, hEq⟩
  · rintro ⟨c, k, hc1, hcp, hEq⟩
    rw [hEq]
    exact nzDigits_mul_pow hp.out.two_le hc1 hcp k

/-- **Sharp Left-Collapse Characterization for Theorem E1**:
`shiftPrecisionExp p d = padicValNat p (Nat.factorial d) ↔ nzDigits p (d + 1) = 1`
(equivalently `d + 1 = c * p ^ k` with `1 ≤ c < p`). -/
theorem shiftPrecisionExp_eq_padicValNat_factorial_iff {p d : ℕ} [hp : Fact p.Prime] :
    shiftPrecisionExp p d = padicValNat p (Nat.factorial d) ↔ nzDigits p (d + 1) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  have hp1 : 1 ≤ p - 1 := by omega
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos (excessRadixSum p d) with hr0 | hr_pos
    · have hE0 : shiftPrecisionExp p d = 0 := by
        unfold shiftPrecisionExp; rw [hr0, Nat.factorial_zero, padicValNat_one']
      have hfac0 : padicValNat p d.factorial = 0 := by omega
      have hd_lt : d < p := by
        by_contra hge
        push Not at hge
        have hp_dvd : p ∣ d.factorial := hp.out.dvd_factorial.2 hge
        have hle := padicValNat_le_of_dvd' (p := p) (Nat.factorial_ne_zero d) hp_dvd
        have hp_val : padicValNat p p = 1 := by simpa using padicValNat_prime_pow' (p := p) 1
        omega
      exact nzDigits_succ_eq_one_of_lt hd_lt
    · set r := excessRadixSum p d
      have hpr_lt : ¬ (p * (r + 1) ≤ d) := by
        intro hle
        have hlt := padicValNat_factorial_lt_of_mul_succ_le (p := p) hle
        rw [← shiftPrecisionExp_eq_padicValNat_factorial] at hlt
        omega
      have hpr_ge : p * r + (p - 1) ≤ d := mul_excessRadixSum_add_le hp2 hr_pos
      have hd_eq : d = p * r + (p - 1) := by
        have hmul : p * (r + 1) = p * r + p := by ring
        omega
      obtain ⟨e, hP_dvd, hds_H, hbound, _⟩ := excessRadixSum_cutoff_structure hp2 hr_pos
      set s := d - r
      set P := p ^ e
      set H := s / P
      have hP_pos : 0 < P := Nat.pow_pos hp_pos
      have hHP : H * P = s := Nat.div_mul_cancel hP_dvd
      have hs_eq : s = (p - 1) * (r + 1) := by
        have hr_le : r ≤ d := excessRadixSum_le p d
        dsimp only [s]
        zify [hr_le, hp_pos]
        rw [hd_eq]
        push_cast [hp_pos]
        ring
      have hr_succ_le : r + 1 ≤ (r / P + 1) * P := by
        have hdm : r = P * (r / P) + r % P := (Nat.div_add_mod r P).symm
        have hlt : r % P < P := Nat.mod_lt r hP_pos
        have hmul : (r / P + 1) * P = P * (r / P) + P := by ring
        omega
      have hH_le : H ≤ (p - 1) * (r / P + 1) := by
        refine Nat.le_of_mul_le_mul_right ?_ hP_pos
        calc H * P = (p - 1) * (r + 1) := by rw [hHP, hs_eq]
          _ ≤ (p - 1) * ((r / P + 1) * P) := Nat.mul_le_mul_left (p - 1) hr_succ_le
          _ = (p - 1) * (r / P + 1) * P := by ring
      have hH_pos : 0 < H := by
        by_contra hH0
        have hH0' : H = 0 := Nat.eq_zero_of_not_pos hH0
        rw [hH0'] at hds_H
        simp [digitSum] at hds_H
        omega
      set q := H / p
      set rem := H % p
      have hds_split : digitSum p H = rem + digitSum p q := by
        unfold digitSum
        rw [Nat.digits_def' (by omega) hH_pos, List.sum_cons]
      have hds_q_le : digitSum p q ≤ q := digitSum_le_self hp2 q
      have hbound' : r / P + rem ≤ p - 1 := hbound
      have hrP_le_q : r / P ≤ q := by omega
      have hH_div : H = p * q + rem := (Nat.div_add_mod H p).symm
      have hchain1 : p * q + rem ≤ (p - 1) * (r / P + 1) := by rwa [← hH_div]
      have hchain2 : (p - 1) * (r / P + 1) ≤ (p - 1) * (q + 1) :=
        Nat.mul_le_mul_left (p - 1) (Nat.add_le_add_right hrP_le_q 1)
      have hident : (p - 1) * (q + 1) + q = p * q + (p - 1) := by
        zify [hp_pos]; ring
      have hrem_q_eq : rem + q = p - 1 := by omega
      have hH_eq_top : H = (p - 1) * (q + 1) := by omega
      have hrP_eq_q : r / P = q := by
        have hmul_eq : (p - 1) * (r / P + 1) = (p - 1) * (q + 1) := by omega
        have hadd_eq : r / P + 1 = q + 1 := Nat.mul_left_cancel (by omega) hmul_eq
        omega
      have hr_succ_eq : r + 1 = (q + 1) * P := by
        have hmul_eq : (p - 1) * (r + 1) = (p - 1) * ((q + 1) * P) := by
          calc (p - 1) * (r + 1) = s := hs_eq.symm
            _ = H * P := hHP.symm
            _ = (p - 1) * (q + 1) * P := by rw [hH_eq_top]
            _ = (p - 1) * ((q + 1) * P) := by ring
        exact Nat.mul_left_cancel (by omega) hmul_eq
      have hd1_eq : d + 1 = (q + 1) * p ^ (e + 1) := by
        have h1 : d + 1 = p * (r + 1) := by
          have : p * (r + 1) = p * r + p := by ring
          omega
        rw [h1, hr_succ_eq, pow_succ']
        ring
      by_cases hqp : q + 1 < p
      · rw [hd1_eq]
        exact nzDigits_mul_pow hp2 (Nat.succ_pos q) hqp (e + 1)
      · have hq_eq : q + 1 = p := by omega
        have hd1_pow : d + 1 = 1 * p ^ (e + 2) := by
          rw [hd1_eq, hq_eq]
          ring
        rw [hd1_pow]
        exact nzDigits_mul_pow hp2 le_rfl (by omega) (e + 2)
  · intro hnz
    obtain ⟨a, ha1, hap, hd1⟩ := eq_mul_pow_of_nzDigits_eq_one (p := p) hnz
    set t := padicValNat p (d + 1)
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · have hd_lt : d < p := by
        rw [ht0, pow_zero, mul_one] at hd1; omega
      have hE0 : shiftPrecisionExp p d = 0 := by
        rw [shiftPrecisionExp_eq_zero_iff]
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp [digitSum]
        · unfold digitSum; rw [Nat.digits_of_lt p d (by omega) hd_lt]; simp; omega
      have hfac0 : padicValNat p d.factorial = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd fun hdvd => by
          have := hp.out.dvd_factorial.1 hdvd; omega
      rw [hE0, hfac0]
    · have hd_eq : d = a * p ^ t - 1 := by omega
      have hr_eq : excessRadixSum p d = a * p ^ (t - 1) - 1 := by
        rw [hd_eq]; exact excessRadixSum_mul_pow_sub_one hp2 ha1 hap ht_pos
      have hpr_eq : p * excessRadixSum p d = a * p ^ t - p := by
        rw [hr_eq]
        have h1 : 1 ≤ a * p ^ (t - 1) := Nat.mul_pos ha1 (Nat.pow_pos hp_pos)
        have h2 : p * (a * p ^ (t - 1)) = a * p ^ t := by
          calc p * (a * p ^ (t - 1)) = a * (p * p ^ (t - 1)) := by ring
            _ = a * p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht_pos]
        have h3 : p ≤ a * p ^ t := by
          calc p = p * 1 := (mul_one p).symm
            _ ≤ p * (a * p ^ (t - 1)) := Nat.mul_le_mul_left p h1
            _ = a * p ^ t := h2
        zify [h1, h3]
        linarith
      rw [shiftPrecisionExp_eq_padicValNat_factorial, hpr_eq, hd_eq]
      have hstep : ∀ k : ℕ, k ≤ p - 1 →
          padicValNat p (a * p ^ t - p + k).factorial = padicValNat p (a * p ^ t - p).factorial := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← add_assoc, Nat.factorial_succ,
            padicValNat_mul' (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), ih (by omega)]
          have hndvd : ¬ p ∣ (a * p ^ t - p + k + 1) := by
            intro hdvd
            have hpt_ge : p ≤ a * p ^ t := by
              have h1 : p ≤ p ^ t := by
                calc p = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ t := Nat.pow_le_pow_right hp_pos ht_pos
              exact le_trans h1 (Nat.le_mul_of_pos_left _ ha1)
            have hp_dvd_apt : p ∣ a * p ^ t :=
              dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
            have hsub_dvd : p ∣ (a * p ^ t - p) := Nat.dvd_sub hp_dvd_apt dvd_rfl
            have hk1_dvd : p ∣ k + 1 := by
              have hadd : (a * p ^ t - p) + (k + 1) = a * p ^ t - p + k + 1 := by omega
              rw [← hadd] at hdvd
              exact (Nat.dvd_add_right hsub_dvd).1 hdvd
            exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega) hk1_dvd
          have h0 : padicValNat p (a * p ^ t - p + k + 1) = 0 := by
            rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hndvd
          rw [Nat.succ_eq_add_one, h0, zero_add]
      have heq_end : a * p ^ t - p + (p - 1) = a * p ^ t - 1 := by
        have h1 : p ≤ p ^ t := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ t := Nat.pow_le_pow_right hp_pos ht_pos
        have h2 : p ≤ a * p ^ t := le_trans h1 (Nat.le_mul_of_pos_left _ ha1)
        omega
      rw [← heq_end, hstep (p - 1) le_rfl]

/-- **Theorem E1 (Monic–Pólya–Primitive Sandwich & Exact Left/Right/Full `p`-adic Collapse)**:
1. `shiftPrecisionExp p d ≤ v_p(d!) ≤ primitiveFixedDivisorExp p d` for every prime `p` and `d : ℕ`.
2. `globalBinomFixedDivisor d ∣ d! ∧ d! ∣ globalPrimBinomFixedDivisor d`.
3. Exact left collapse: `shiftPrecisionExp p d = v_p(d!) ↔ nzDigits p (d + 1) = 1`.
4. Exact right collapse: `v_p(d!) = primitiveFixedDivisorExp p d ↔ nzDigits p (d + 1) = 1`.
5. Exact full collapse: `shiftPrecisionExp p d = primitiveFixedDivisorExp p d ↔ nzDigits p (d + 1) = 1`. -/
theorem monic_polya_primitive_sandwich {p d : ℕ} [hp : Fact p.Prime] :
    (shiftPrecisionExp p d ≤ padicValNat p (Nat.factorial d) ∧
      padicValNat p (Nat.factorial d) ≤ primitiveFixedDivisorExp p d) ∧
    (globalBinomFixedDivisor d ∣ Nat.factorial d ∧
      Nat.factorial d ∣ globalPrimBinomFixedDivisor d) ∧
    (shiftPrecisionExp p d = padicValNat p (Nat.factorial d) ↔ nzDigits p (d + 1) = 1) ∧
    (padicValNat p (Nat.factorial d) = primitiveFixedDivisorExp p d ↔ nzDigits p (d + 1) = 1) ∧
    (shiftPrecisionExp p d = primitiveFixedDivisorExp p d ↔ nzDigits p (d + 1) = 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hleft_padic : ∀ q : ℕ, [Fact q.Prime] → shiftPrecisionExp q d ≤ padicValNat q (Nat.factorial d) := by
    intro q hq
    rcases Nat.eq_zero_or_pos (excessRadixSum q d) with hr0 | hr_pos
    · have hE0 : shiftPrecisionExp q d = 0 := by
        unfold shiftPrecisionExp; rw [hr0, Nat.factorial_zero, padicValNat_one']
      rw [hE0]; exact Nat.zero_le _
    · rw [shiftPrecisionExp_eq_padicValNat_factorial]
      have hlt := mul_excessRadixSum_lt hq.out.two_le hr_pos
      exact padicValNat_le_of_dvd' (Nat.factorial_ne_zero d) (Nat.factorial_dvd_factorial (le_of_lt hlt))
  have hright_padic : padicValNat p (Nat.factorial d) ≤ primitiveFixedDivisorExp p d := by
    unfold primitiveFixedDivisorExp
    have hnz : 1 ≤ nzDigits p (d + 1) := nzDigits_succ_pos hp2 d
    omega
  have hdiv_left : globalBinomFixedDivisor d ∣ Nat.factorial d := by
    unfold globalBinomFixedDivisor
    rw [factorial_eq_prod_prime_pow d]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hq' : q.Prime := (Finset.mem_filter.1 hq).2
    have : Fact q.Prime := ⟨hq'⟩
    exact pow_dvd_pow q (hleft_padic q)
  have hdiv_right : Nat.factorial d ∣ globalPrimBinomFixedDivisor d :=
    dvd_mul_right _ _
  have hleft_iff : shiftPrecisionExp p d = padicValNat p (Nat.factorial d) ↔ nzDigits p (d + 1) = 1 :=
    shiftPrecisionExp_eq_padicValNat_factorial_iff
  have hright_iff : padicValNat p (Nat.factorial d) = primitiveFixedDivisorExp p d ↔ nzDigits p (d + 1) = 1 := by
    have hnz : 1 ≤ nzDigits p (d + 1) := nzDigits_succ_pos hp2 d
    unfold primitiveFixedDivisorExp
    omega
  refine ⟨⟨hleft_padic p, hright_padic⟩, ⟨hdiv_left, hdiv_right⟩, hleft_iff, hright_iff, ?_⟩
  constructor
  · intro heq
    have hE_le := hleft_padic p
    have hnz := nzDigits_succ_pos hp2 d
    unfold primitiveFixedDivisorExp at heq
    omega
  · intro hnz
    rw [hleft_iff.2 hnz, hright_iff.2 hnz]

/-- **Theorem E2 (Strict Global Separation for All `d ≥ 2`)**:
For every `d ≥ 2`, `globalBinomFixedDivisor d < d! < globalPrimBinomFixedDivisor d`. -/
theorem monic_polya_primitive_strict_of_ge_two {d : ℕ} (hd : 2 ≤ d) :
    globalBinomFixedDivisor d < Nat.factorial d ∧
      Nat.factorial d < globalPrimBinomFixedDivisor d := by
  have hfrom_prime : ∀ p : ℕ, [Fact p.Prime] → p ≤ d →
      2 ≤ nzDigits p (d + 1) → shiftPrecisionExp p d < padicValNat p d.factorial →
      globalBinomFixedDivisor d < Nat.factorial d ∧
        Nat.factorial d < globalPrimBinomFixedDivisor d := by
    intro p hp hpd hnz hlt
    have hs := (monic_polya_primitive_sandwich (p := p) (d := d)).2.1
    constructor
    · refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.factorial_pos d) hs.1) ?_
      intro heq
      have hval := congr_arg (padicValNat p) heq
      have hval_G : padicValNat p (globalBinomFixedDivisor d) = shiftPrecisionExp p d := by
        unfold globalBinomFixedDivisor
        rw [padicValNat_prod_prime_pow _ (fun q hq => (Finset.mem_filter.1 hq).2)]
        have hp_mem : p ∈ (Finset.range (d + 1)).filter Nat.Prime :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp.out⟩
        simp [hp_mem]
      rw [hval_G] at hval
      omega
    · unfold globalPrimBinomFixedDivisor
      have hL_ge : 2 ≤ stirlingBinomExcess d := by
        have hp_dvd : p ^ (nzDigits p (d + 1) - 1) ∣ stirlingBinomExcess d := by
          rw [← padicValNat_stirlingBinomExcess (p := p) d, Nat.padicValNat_def]
          exact pow_multiplicity_dvd p (stirlingBinomExcess d)
        have hle := Nat.le_of_dvd (stirlingBinomExcess_pos d) hp_dvd
        have hp_le_pow : p ≤ p ^ (nzDigits p (d + 1) - 1) := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (nzDigits p (d + 1) - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
        have := hp.out.two_le
        omega
      calc Nat.factorial d = Nat.factorial d * 1 := (mul_one _).symm
        _ < Nat.factorial d * stirlingBinomExcess d :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos d)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hnz2 : 2 ≤ nzDigits 2 (d + 1)
  · -- Case 1: `p = 2` witnesses strict separation
    refine hfrom_prime 2 hd hnz2 ?_
    obtain ⟨hd2, hr_lt⟩ := excessRadixSum_two_eq (d := d) (by omega)
    set r := excessRadixSum 2 d
    have hr_ne : r ≠ 2 ^ Nat.log 2 d - 1 := by
      intro heq
      have hpow : d + 1 = 2 ^ (Nat.log 2 d + 1) := by
        have h1 : 1 ≤ 2 ^ Nat.log 2 d := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ']
        omega
      have hnz1 : nzDigits 2 (d + 1) = 1 := by
        rw [hpow]
        have hdig : ∀ m : ℕ, Nat.digits 2 (2 ^ m) = List.replicate m 0 ++ [1] := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.digits_def' (by omega) (Nat.pow_pos (by omega)), pow_succ',
              Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega), ih]
            simp [List.replicate_succ]
        unfold nzDigits
        rw [hdig, List.filter_append]
        have h0 : (List.replicate (Nat.log 2 d + 1) 0).filter (· ≠ 0) = [] := by
          induction (Nat.log 2 d + 1) with
          | zero => simp
          | succ k _ => simp [List.replicate_succ]
        rw [h0]
        simp
      omega
    have h2r_le : 2 * (r + 1) ≤ d := by omega
    rw [shiftPrecisionExp_eq_padicValNat_factorial]
    exact padicValNat_factorial_lt_of_mul_succ_le h2r_le
  · -- Case 2: `nzDigits 2 (d + 1) = 1`, so `d + 1 = 2 ^ m` with `m ≥ 2`, `d ≥ 3`; use `p = 3`
    have hnz2_eq : nzDigits 2 (d + 1) = 1 := by
      have := nzDigits_succ_pos (p := 2) (by omega) d
      omega
    obtain ⟨a, ha1, ha2, hd1⟩ := eq_mul_pow_of_nzDigits_eq_one (p := 2) hnz2_eq
    have ha_eq : a = 1 := by omega
    rw [ha_eq, one_mul] at hd1
    set m := padicValNat 2 (d + 1)
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      interval_cases m
      · simp at hd1; omega
      · simp at hd1; omega
    have hd_ge3 : 3 ≤ d := by
      have h4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge2
      omega
    have h3_ndvd : ¬ 3 ∣ d + 1 := by
      rw [hd1]
      intro hdvd
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvd
      omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hnz3 : 2 ≤ nzDigits 3 (d + 1) := by
      by_contra hlt
      have hnz3_eq : nzDigits 3 (d + 1) = 1 := by
        have := nzDigits_succ_pos (p := 3) (by omega) d
        omega
      obtain ⟨b, hb1, hb3, hd3⟩ := eq_mul_pow_of_nzDigits_eq_one (p := 3) hnz3_eq
      set t := padicValNat 3 (d + 1)
      have ht0 : t = 0 := by
        by_contra hne
        exact h3_ndvd (hd3 ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hne) b)
      rw [ht0, pow_zero, mul_one] at hd3
      omega
    refine hfrom_prime 3 hd_ge3 hnz3 ?_
    rcases Nat.eq_zero_or_pos (excessRadixSum 3 d) with hr0 | hr_pos
    · have hE0 : shiftPrecisionExp 3 d = 0 := by
        unfold shiftPrecisionExp; rw [hr0, Nat.factorial_zero, padicValNat_one']
      rw [hE0]
      have h3_dvd : 3 ∣ d.factorial := Nat.prime_three.dvd_factorial.2 hd_ge3
      have hle := padicValNat_le_of_dvd' (p := 3) (Nat.factorial_ne_zero d) h3_dvd
      have h31 : padicValNat 3 3 = 1 := by simpa using padicValNat_prime_pow' (p := 3) 1
      omega
    · have h3r := mul_excessRadixSum_add_le (p := 3) (by omega) hr_pos
      have hne : d ≠ 3 * excessRadixSum 3 d + 2 := by
        intro heq
        apply h3_ndvd
        exact ⟨excessRadixSum 3 d + 1, by omega⟩
      have h3r_succ : 3 * (excessRadixSum 3 d + 1) ≤ d := by omega
      rw [shiftPrecisionExp_eq_padicValNat_factorial]
      exact padicValNat_factorial_lt_of_mul_succ_le h3r_succ

/-! ## Section 8: Bonus Theorem F — Exact `m = 1` Classification for `j`-Pinned Fixed Divisors -/

/-- Exact vanishing criterion for polynomials over `ZMod p` in terms of residue classes mod `p - 1`. -/
private lemma poly_eval_zero_zmod_iff {p d : ℕ} [hp : Fact p.Prime] (G : Polynomial (ZMod p))
    (hdeg : G.natDegree ≤ d) :
    (∀ x : ZMod p, G.eval x = 0) ↔
      G.coeff 0 = 0 ∧
        ∀ r ∈ Finset.Icc 1 (p - 1),
          ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = r % (p - 1)),
            G.coeff k = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1_pos : 0 < p - 1 := by omega
  let redG : Polynomial (ZMod p) :=
    Polynomial.C (G.coeff 0) +
      ∑ r ∈ Finset.Icc 1 (p - 1),
        Polynomial.C
          (∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = r % (p - 1)),
            G.coeff k) * Polynomial.X ^ r
  have hred_eval : ∀ x : ZMod p, redG.eval x = G.eval x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      dsimp only [redG]
      rw [Polynomial.eval_add, Polynomial.eval_C]
      conv_rhs => rw [← Polynomial.coeff_zero_eq_eval_zero]
      have hsum0 : (∑ r ∈ Finset.Icc 1 (p - 1),
          Polynomial.C
            (∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = r % (p - 1)),
              G.coeff k) * Polynomial.X ^ r).eval 0 = 0 := by
        change (Polynomial.evalRingHom (0 : ZMod p)) _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : r ≠ 0 := by have := (Finset.mem_Icc.1 hr).1; omega
        simp [zero_pow hr1]
      rw [hsum0, add_zero]
    · have hx_pow : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
      have hx_mod : ∀ n : ℕ, x ^ n = x ^ (n % (p - 1)) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p - 1)]
        rw [pow_add, pow_mul, hx_pow, one_pow, one_mul]
      have hG_sum : G.eval x = G.coeff 0 +
          ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k), G.coeff k * x ^ k := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ']
        simp only [pow_zero, mul_one, add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega),
            Nat.succ_pos k⟩
        · intro k₁ _ k₂ _ h; omega
        · intro k hk
          have hk1 := (Finset.mem_filter.1 hk).2
          have hkr := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
          exact ⟨k - 1, Finset.mem_range.2 (by omega), Nat.sub_add_cancel hk1⟩
        · intro _ _; rfl
      rw [hG_sum]
      dsimp only [redG]
      rw [Polynomial.eval_add, Polynomial.eval_C]
      congr 1
      change (Polynomial.evalRingHom x) _ = _
      rw [map_sum]
      let cls : ℕ → ℕ := fun k => if k % (p - 1) = 0 then p - 1 else k % (p - 1)
      have hcls_maps : ∀ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k),
          cls k ∈ Finset.Icc 1 (p - 1) := by
        intro k _
        dsimp only [cls]
        rw [Finset.mem_Icc]
        split_ifs with h0
        · omega
        · have := Nat.mod_lt k hp1_pos
          omega
      rw [← Finset.sum_fiberwise_of_maps_to hcls_maps (fun k => G.coeff k * x ^ k)]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      have hfilt_eq :
          (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = r % (p - 1)) =
          ((Finset.range (d + 1)).filter (fun k => 1 ≤ k)).filter (fun k => cls k = r) := by
        ext k
        simp only [Finset.mem_filter, cls]
        have hr_bounds := Finset.mem_Icc.1 hr
        constructor
        · rintro ⟨hk, hk1, hmod⟩
          refine ⟨⟨hk, hk1⟩, ?_⟩
          by_cases hr_top : r = p - 1
          · rw [hr_top, Nat.mod_self] at hmod
            simp [hmod, hr_top]
          · have hrmod : r % (p - 1) = r := Nat.mod_eq_of_lt (by omega)
            rw [hrmod] at hmod
            have hr_ne0 : r ≠ 0 := by omega
            simp [hmod, hr_ne0]
        · rintro ⟨⟨hk, hk1⟩, hcls⟩
          refine ⟨hk, hk1, ?_⟩
          split_ifs at hcls with h0
          · rw [h0, ← hcls, Nat.mod_self]
          · rw [hcls, Nat.mod_eq_of_lt (by
              have := Nat.mod_lt k hp1_pos; omega)]
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcls_eq : cls k = r := (Finset.mem_filter.1 hk).2
      have hpow_eq : x ^ r = x ^ k := by
        rw [hx_mod r, hx_mod k]
        dsimp only [cls] at hcls_eq
        split_ifs at hcls_eq with h0
        · rw [h0, ← hcls_eq, Nat.mod_self]
        · rw [← hcls_eq, Nat.mod_eq_of_lt (Nat.mod_lt k hp1_pos)]
      rw [hpow_eq]
  have hred_coeff : ∀ r : ℕ, redG.coeff r =
      if r = 0 then G.coeff 0
      else if r ∈ Finset.Icc 1 (p - 1) then
        ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = r % (p - 1)),
          G.coeff k
      else 0 := by
    intro r
    dsimp only [redG]
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    change (if r = 0 then G.coeff 0 else 0) + (Polynomial.lcoeff (ZMod p) r) _ = _
    rw [map_sum]
    have hsum_coeff : ∑ s ∈ Finset.Icc 1 (p - 1),
        (Polynomial.lcoeff (ZMod p) r)
          (Polynomial.C
            (∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = s % (p - 1)),
              G.coeff k) * Polynomial.X ^ s) =
        if r ∈ Finset.Icc 1 (p - 1) then
          ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = r % (p - 1)),
            G.coeff k
        else 0 := by
      have hterm : ∀ s ∈ Finset.Icc 1 (p - 1),
          (Polynomial.lcoeff (ZMod p) r)
            (Polynomial.C
              (∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = s % (p - 1)),
                G.coeff k) * Polynomial.X ^ s) =
          if s = r then
            ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k ∧ k % (p - 1) = s % (p - 1)),
              G.coeff k
          else 0 := by
        intro s _
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hsr : s = r
        · simp [hsr]
        · simp [hsr, Ne.symm hsr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [hsum_coeff]
    by_cases hr0 : r = 0
    · subst hr0
      have hnot : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
      simp [hnot]
    · simp [hr0]
  have hred_deg : redG.natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [hred_coeff r]
    have hr0 : r ≠ 0 := by omega
    have hrnot : r ∉ Finset.Icc 1 (p - 1) := by
      rw [Finset.mem_Icc]; omega
    simp [hr0, hrnot]
  constructor
  · intro hall
    have hred0 : redG = 0 := by
      by_contra hne
      have hsub : (Finset.univ : Finset (ZMod p)).val ≤ redG.roots := by
        rw [Multiset.le_iff_count]
        intro a
        have h1 : Multiset.count a (Finset.univ : Finset (ZMod p)).val = 1 :=
          Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)
        rw [h1]
        have hev0 : redG.eval a = 0 := by rw [hred_eval a, hall a]
        exact (Polynomial.count_roots redG).symm ▸
          Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hne).2 hev0)
      have hcard := Multiset.card_le_card hsub
      have hroots := Polynomial.card_roots' redG
      change (Finset.univ : Finset (ZMod p)).card ≤ redG.roots.card at hcard
      rw [Finset.card_univ, ZMod.card] at hcard
      omega
    refine ⟨?_, fun r hr => ?_⟩
    · have h0 := congr_arg (fun P : Polynomial (ZMod p) => P.coeff 0) hred0
      rw [hred_coeff 0] at h0
      simpa using h0
    · have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.1 hr).1; omega
      have hcr := congr_arg (fun P : Polynomial (ZMod p) => P.coeff r) hred0
      rw [hred_coeff r] at hcr
      simpa [hr0, hr] using hcr
  · rintro ⟨hc0, hsum⟩ x
    rw [← hred_eval x]
    have hred0 : redG = 0 := by
      ext r
      rw [hred_coeff r, Polynomial.coeff_zero]
      split_ifs with hr0 hr_mem
      · exact hc0
      · exact hsum r hr_mem
      · rfl
    simp [hred0]

/-- **Bonus Theorem F (`jPinned_fixedDivisor_eq_zero_iff`)**:
For every prime `p` and every `0 ≤ j ≤ d`, NO binomially weighted degree-`d` polynomial with
`¬ p ∣ c j` vanishes identically modulo `p` (equivalently `P_{p, d}^{(j)} = 0`) if and only if
`j = 0 ∨ (j = d ∧ digitSum p d ≤ p - 1) ∨ ∃ e b a, 1 ≤ b ∧ b ≤ a ∧ a ≤ p - 1 ∧ d = a * p ^ e ∧ j = b * p ^ e`. -/
theorem jPinned_fixedDivisor_eq_zero_iff {p d j : ℕ} [hp : Fact p.Prime] (hj : j ≤ d) :
    (∀ c : ℕ → ℤ, ¬ ((p : ℤ) ∣ c j) →
      ∃ x : ℤ, ¬ ((p : ℤ) ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k)) ↔
      j = 0 ∨ (j = d ∧ digitSum p d ≤ p - 1) ∨
        ∃ e b a : ℕ, 1 ≤ b ∧ b ≤ a ∧ a ≤ p - 1 ∧ d = a * p ^ e ∧ j = b * p ^ e := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : 0 < p := hp.out.pos
  have hp1_pos : 0 < p - 1 := by omega
  -- Step 1: Equivalent Lucas-support uniqueness condition
  have hstep1 :
      (∀ c : ℕ → ℤ, ¬ ((p : ℤ) ∣ c j) →
        ∃ x : ℤ, ¬ ((p : ℤ) ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k)) ↔
      j = 0 ∨
        (¬ p ∣ d.choose j ∧
          ∀ k ≤ d, 1 ≤ k → ¬ p ∣ d.choose k → k % (p - 1) = j % (p - 1) → k = j) := by
    constructor
    · intro hno_van
      by_cases hj0 : j = 0
      · exact Or.inl hj0
      right
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hndvd_j : ¬ p ∣ d.choose j := by
        intro hdvd
        obtain ⟨x, hx⟩ := hno_van (fun k => if k = j then 1 else 0) (by
          simp only [↓reduceIte]
          intro h1
          have := Int.natCast_dvd.1 h1
          exact hp.out.not_dvd_one this)
        apply hx
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one]
          exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hdvd) _
        · intro k _ hkj; simp [hkj]
        · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) hnot
      refine ⟨hndvd_j, fun k hk hk1 hndvd_k hmod => ?_⟩
      by_contra hkj
      let c : ℕ → ℤ := fun r =>
        if r = j then (d.choose k : ℤ)
        else if r = k then -(d.choose j : ℤ)
        else 0
      have hcj : ¬ ((p : ℤ) ∣ c j) := by
        dsimp only [c]; simp only [↓reduceIte]
        intro hdvd; exact hndvd_k (Int.natCast_dvd_natCast.1 hdvd)
      obtain ⟨x, hx⟩ := hno_van c hcj
      apply hx
      have hsum_eval : ∑ r ∈ Finset.range (d + 1), (d.choose r : ℤ) * c r * x ^ r =
          (d.choose j : ℤ) * (d.choose k : ℤ) * (x ^ j - x ^ k) := by
        have hsub : ({j, k} : Finset ℕ) ⊆ Finset.range (d + 1) := by
          intro r hr
          rcases Finset.mem_insert.1 hr with rfl | hrk
          · exact Finset.mem_range.2 (Nat.lt_succ_of_le hj)
          · rw [Finset.mem_singleton.1 hrk]
            exact Finset.mem_range.2 (Nat.lt_succ_of_le hk)
        rw [← Finset.sum_subset hsub (fun r _ hrnot => by
          have hrj : r ≠ j := fun h => hrnot (Finset.mem_insert.2 (Or.inl h))
          have hrk : r ≠ k := fun h => hrnot (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
          dsimp only [c]; simp [hrj, hrk])]
        rw [Finset.sum_pair (Ne.symm hkj)]
        dsimp only [c]
        simp only [↓reduceIte, hkj]
        ring
      rw [hsum_eval]
      refine dvd_mul_of_dvd_right ?_ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero]
      by_cases hx0 : (x : ZMod p) = 0
      · rw [hx0, zero_pow (by omega), zero_pow (by omega)]
      · have hxpow : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
        have hxmod : ∀ n : ℕ, (x : ZMod p) ^ n = (x : ZMod p) ^ (n % (p - 1)) := by
          intro n
          conv_lhs => rw [← Nat.div_add_mod n (p - 1)]
          rw [pow_add, pow_mul, hxpow, one_pow, one_mul]
        rw [hxmod j, hxmod k, hmod]
    · rintro (rfl | ⟨hndvd_j, huniq⟩) c hcj
      · refine ⟨0, ?_⟩
        rw [Finset.sum_eq_single 0]
        · simpa using hcj
        · intro k _ hk0; simp [zero_pow hk0]
        · intro hnot; exact absurd (Finset.mem_range.2 (Nat.succ_pos d)) hnot
      · by_cases hj0 : j = 0
        · subst hj0
          refine ⟨0, ?_⟩
          rw [Finset.sum_eq_single 0]
          · simpa using hcj
          · intro k _ hk0; simp [zero_pow hk0]
          · intro hnot; exact absurd (Finset.mem_range.2 (Nat.succ_pos d)) hnot
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        by_contra hall
        push Not at hall
        let G : Polynomial (ZMod p) :=
          ∑ k ∈ Finset.range (d + 1),
            Polynomial.C ((d.choose k : ZMod p) * (c k : ZMod p)) * Polynomial.X ^ k
        have hG_deg : G.natDegree ≤ d := by
          refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le d, fun k hk => ?_⟩
          change (Polynomial.C ((d.choose k : ZMod p) * (c k : ZMod p)) * Polynomial.X ^ k).natDegree ≤ d
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_X_pow]
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hG_coeff : ∀ k : ℕ, G.coeff k =
            if k ∈ Finset.range (d + 1) then (d.choose k : ZMod p) * (c k : ZMod p) else 0 := by
          intro k
          dsimp only [G]
          change (Polynomial.lcoeff (ZMod p) k) _ = _
          rw [map_sum]
          have hterm : ∀ m ∈ Finset.range (d + 1),
              (Polynomial.lcoeff (ZMod p) k)
                (Polynomial.C ((d.choose m : ZMod p) * (c m : ZMod p)) * Polynomial.X ^ m) =
              if m = k then (d.choose m : ZMod p) * (c m : ZMod p) else 0 := by
            intro m _
            simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            by_cases hmk : m = k
            · simp [hmk]
            · simp [hmk, Ne.symm hmk]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hG_van : ∀ x : ZMod p, G.eval x = 0 := by
          intro x
          rcases ZMod.intCast_surjective x with ⟨z, rfl⟩
          dsimp only [G]
          change (Polynomial.evalRingHom (z : ZMod p)) _ = 0
          rw [map_sum]
          have hcast :
              ∑ k ∈ Finset.range (d + 1),
                (Polynomial.evalRingHom (z : ZMod p))
                  (Polynomial.C ((d.choose k : ZMod p) * (c k : ZMod p)) * Polynomial.X ^ k) =
              ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * z ^ k : ℤ) : ZMod p) := by
            push_cast
            refine Finset.sum_congr rfl fun k _ => by simp
          rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hall z
        have hcrit := (poly_eval_zero_zmod_iff G hG_deg).1 hG_van
        let r := if j % (p - 1) = 0 then p - 1 else j % (p - 1)
        have hr_mem : r ∈ Finset.Icc 1 (p - 1) := by
          dsimp only [r]
          rw [Finset.mem_Icc]
          split_ifs with h0
          · omega
          · have := Nat.mod_lt j hp1_pos; omega
        have hr_mod : r % (p - 1) = j % (p - 1) := by
          dsimp only [r]
          split_ifs with h0
          · rw [h0, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (Nat.mod_lt j hp1_pos)
        have hsum0 := hcrit.2 r hr_mem
        rw [Finset.sum_eq_single j] at hsum0
        · rw [hG_coeff j] at hsum0
          simp only [Finset.mem_range.2 (Nat.lt_succ_of_le hj), ↓reduceIte] at hsum0
          rcases mul_eq_zero.1 hsum0 with hch0 | hcj0
          · exact hndvd_j ((ZMod.natCast_eq_zero_iff _ p).1 hch0)
          · exact hcj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hcj0)
        · intro k hk hkj
          have hk_spec := Finset.mem_filter.1 hk
          have hk_le : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_spec.1)
          rw [hG_coeff k]
          simp only [hk_spec.1, ↓reduceIte]
          have hdvd_k : p ∣ d.choose k := by
            by_contra hndvd_k
            exact hkj (huniq k hk_le hk_spec.2.1 hndvd_k (hk_spec.2.2.trans hr_mod))
          rw [(ZMod.natCast_eq_zero_iff _ p).2 hdvd_k, zero_mul]
        · intro hnot
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj), hj1, hr_mod.symm⟩) hnot
  rw [hstep1]
  -- Step 2: Combinatorial base-`p` digit classification for `1 ≤ j ≤ d`
  by_cases hj0 : j = 0
  · subst hj0; simp
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  simp only [hj0, false_or]
  constructor
  · rintro ⟨hndvd_j, huniq⟩
    have hdig_le : ∀ i : ℕ, j / p ^ i % p ≤ d / p ^ i % p :=
      (not_dvd_choose_iff_digits_le d j).1 hndvd_j
    -- Swap obstruction: no `e₁ ≠ e₂` with `j_{e₁} ≥ 1` and `j_{e₂} < d_{e₂}`
    have hno_swap : ∀ e₁ e₂ : ℕ, e₁ ≠ e₂ → 1 ≤ j / p ^ e₁ % p → j / p ^ e₂ % p = d / p ^ e₂ % p := by
      intro e₁ e₂ hne hj_e1
      by_contra hne_dig
      have hlt_e2 : j / p ^ e₂ % p < d / p ^ e₂ % p := lt_of_le_of_ne (hdig_le e₂) hne_dig
      set M := max (Nat.digits p d).length (max e₁ e₂ + 1)
      let f : ℕ → ℕ := fun i =>
        if i = e₁ then j / p ^ e₁ % p - 1
        else if i = e₂ then j / p ^ e₂ % p + 1
        else j / p ^ i % p
      have hf_le_d : ∀ i < M, f i ≤ d / p ^ i % p := by
        intro i _
        dsimp only [f]
        split_ifs with h1 h2
        · rw [h1]; have := hdig_le e₁; omega
        · rw [h2]; omega
        · exact hdig_le i
      have hf_lt_p : ∀ i < M, f i < p := fun i hi =>
        lt_of_le_of_lt (hf_le_d i hi) (Nat.mod_lt _ hp_pos)
      let k := ∑ i ∈ Finset.range M, f i * p ^ i
      have hk_dig : ∀ i : ℕ, k / p ^ i % p = if i < M then f i else 0 :=
        sum_digits_div_pow_mod hp2 f hf_lt_p
      have hk_le_d : k ≤ d := by
        have hd_big : d = ∑ i ∈ Finset.range M, (d / p ^ i % p) * p ^ i := by
          conv_lhs => rw [eq_sum_digits_pow (b := p) d]
          have hcongr : ∑ m ∈ Finset.range (Nat.digits p d).length, (Nat.digits p d).getD m 0 * p ^ m =
              ∑ m ∈ Finset.range (Nat.digits p d).length, (d / p ^ m % p) * p ^ m :=
            Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
          rw [hcongr]
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi; push Not at hi
          rw [div_pow_eq_zero_of_digits_length_le hp2 d i hi, Nat.zero_mod, zero_mul]
        rw [hd_big]
        exact Finset.sum_le_sum fun i hi =>
          Nat.mul_le_mul_right _ (hf_le_d i (Finset.mem_range.1 hi))
      have hk_ndvd : ¬ p ∣ d.choose k := by
        rw [not_dvd_choose_iff_digits_le]
        intro i
        rw [hk_dig i]
        split_ifs with hiM
        · exact hf_le_d i hiM
        · exact Nat.zero_le _
      have he1_lt : e₁ < M := by omega
      have he2_lt : e₂ < M := by omega
      have hk_pos : 1 ≤ k := by
        have hterm : 1 ≤ f e₂ * p ^ e₂ := by
          dsimp only [f]
          simp only [hne.symm, ↓reduceIte]
          exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hp_pos)
        exact le_trans hterm (Finset.single_le_sum (f := fun i => f i * p ^ i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 he2_lt))
      have hj_big : j = ∑ i ∈ Finset.range M, (j / p ^ i % p) * p ^ i := by
        have hlen_j : (Nat.digits p j).length ≤ M := by
          have : (Nat.digits p j).length ≤ (Nat.digits p d).length := by
            by_contra hgt
            push Not at hgt
            have hlast_pos : 0 < (Nat.digits p j).length := by omega
            have hlt : d < p ^ (Nat.digits p d).length := Nat.lt_base_pow_length_digits (by omega)
            have hj_ge : p ^ ((Nat.digits p j).length - 1) ≤ j := by
              have h1 := Nat.base_pow_length_digits_le p j (by omega) (by omega)
              have hpow : p ^ (Nat.digits p j).length = p * p ^ ((Nat.digits p j).length - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hlast_pos, pow_succ']
              rw [hpow] at h1
              exact Nat.le_of_mul_le_mul_left h1 hp_pos
            have hpow_le : p ^ (Nat.digits p d).length ≤ p ^ ((Nat.digits p j).length - 1) :=
              Nat.pow_le_pow_right hp_pos (by omega)
            omega
          exact le_trans this (le_max_left _ _)
        conv_lhs => rw [eq_sum_digits_pow (b := p) j]
        have hcongr : ∑ m ∈ Finset.range (Nat.digits p j).length, (Nat.digits p j).getD m 0 * p ^ m =
            ∑ m ∈ Finset.range (Nat.digits p j).length, (j / p ^ m % p) * p ^ m :=
          Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
        rw [hcongr]
        refine Finset.sum_subset (Finset.range_mono hlen_j) fun i _ hi => ?_
        rw [Finset.mem_range] at hi; push Not at hi
        rw [div_pow_eq_zero_of_digits_length_le hp2 j i hi, Nat.zero_mod, zero_mul]
      have hmod_eq : k % (p - 1) = j % (p - 1) := by
        have hp_mod : p ≡ 1 [MOD (p - 1)] :=
          ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
        have hgen : ∀ g : ℕ → ℕ, (∑ i ∈ Finset.range M, g i * p ^ i) ≡
            (∑ i ∈ Finset.range M, g i) [MOD (p - 1)] := by
          intro g
          induction M with
          | zero => simp [Nat.ModEq.refl]
          | succ m ihm =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            refine ihm.add ?_
            have hpow := hp_mod.pow m
            rw [one_pow] at hpow
            simpa using Nat.ModEq.mul_left (g m) hpow
        have hsum_eq : ∑ i ∈ Finset.range M, f i = ∑ i ∈ Finset.range M, j / p ^ i % p := by
          have hpair : ({e₁, e₂} : Finset ℕ) ⊆ Finset.range M := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx2
            · exact Finset.mem_range.2 he1_lt
            · rw [Finset.mem_singleton.1 hx2]; exact Finset.mem_range.2 he2_lt
          rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hnot := (Finset.mem_sdiff.1 hi).2
            have hi1 : i ≠ e₁ := fun h => hnot (Finset.mem_insert.2 (Or.inl h))
            have hi2 : i ≠ e₂ := fun h => hnot (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
            dsimp only [f]; simp [hi1, hi2]
          · rw [Finset.sum_pair hne, Finset.sum_pair hne]
            dsimp only [f]
            simp only [↓reduceIte, hne.symm]
            omega
        have hk_mod := hgen f
        have hj_mod := hgen (fun i => j / p ^ i % p)
        rw [← hj_big] at hj_mod
        change k ≡ ∑ i ∈ Finset.range M, f i [MOD (p - 1)] at hk_mod
        rw [hsum_eq] at hk_mod
        exact hk_mod.trans hj_mod.symm
      have hkj_eq := huniq k hk_le_d hk_pos hk_ndvd hmod_eq
      have hdig_e1 := congr_arg (fun n => n / p ^ e₁ % p) hkj_eq
      rw [hk_dig e₁] at hdig_e1
      simp only [he1_lt, ↓reduceIte, f] at hdig_e1
      omega
    -- Count nonzero base-`p` digit positions of `j`
    have hpos_j : 1 ≤ (digitPositions p j).card := by
      rw [← nzDigits_eq_card_digitPositions]; exact nzDigits_pos_of_pos hp2 hj1
    by_cases hcard2 : 2 ≤ (digitPositions p j).card
    · -- Subcase 1: at least two nonzero digits -> `j = d` and `digitSum p d ≤ p - 1`
      left
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < (digitPositions p j).card)
      have hj_e1 : 1 ≤ j / p ^ e₁ % p := by
        have := (mem_digitPositions_iff hp2 j e₁).1 he₁; omega
      have hj_e2 : 1 ≤ j / p ^ e₂ % p := by
        have := (mem_digitPositions_iff hp2 j e₂).1 he₂; omega
      have hall_eq : ∀ i : ℕ, j / p ^ i % p = d / p ^ i % p := by
        intro i
        by_cases hi1 : i = e₁
        · rw [hi1]; exact hno_swap e₂ e₁ hne.symm hj_e2
        · exact hno_swap e₁ i (Ne.symm hi1) hj_e1
      have hj_eq_d : j = d := by
        set M := max (Nat.digits p d).length (Nat.digits p j).length
        have hsum_eq : ∀ n : ℕ, (Nat.digits p n).length ≤ M →
            n = ∑ i ∈ Finset.range M, (n / p ^ i % p) * p ^ i := by
          intro n hn
          conv_lhs => rw [eq_sum_digits_pow (b := p) n]
          have hcongr : ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0 * p ^ m =
              ∑ m ∈ Finset.range (Nat.digits p n).length, (n / p ^ m % p) * p ^ m :=
            Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
          rw [hcongr]
          refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
          rw [Finset.mem_range] at hi; push Not at hi
          rw [div_pow_eq_zero_of_digits_length_le hp2 n i hi, Nat.zero_mod, zero_mul]
        rw [hsum_eq j (le_max_right _ _), hsum_eq d (le_max_left _ _)]
        exact Finset.sum_congr rfl fun i _ => by rw [hall_eq i]
      refine ⟨hj_eq_d, ?_⟩
      by_contra hgt
      push Not at hgt
      set L := (Nat.digits p d).length
      have hsum_d : ∑ i ∈ Finset.range L, d / p ^ i % p = digitSum p d := by
        rw [digitSum_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => (digits_getD_eq_div_mod hp2 d i).symm
      obtain ⟨g, hg_le, hg_sum⟩ := exists_sub_le_sum (Finset.range L) (fun i => d / p ^ i % p)
        (digitSum p d - (p - 1)) (by rw [hsum_d]; omega)
      have hg_lt_p : ∀ i < L, g i < p := fun i hi =>
        lt_of_le_of_lt (hg_le i (Finset.mem_range.2 hi)) (Nat.mod_lt _ hp_pos)
      let k := ∑ i ∈ Finset.range L, g i * p ^ i
      have hk_dig : ∀ i : ℕ, k / p ^ i % p = if i < L then g i else 0 :=
        sum_digits_div_pow_mod hp2 g hg_lt_p
      have hk_le_d : k ≤ d := by
        conv_rhs => rw [eq_sum_digits_pow (b := p) d]
        exact Finset.sum_le_sum fun i hi => by
          rw [digits_getD_eq_div_mod hp2]
          exact Nat.mul_le_mul_right _ (hg_le i hi)
      have hk_ndvd : ¬ p ∣ d.choose k := by
        rw [not_dvd_choose_iff_digits_le]
        intro i; rw [hk_dig i]
        split_ifs with hiL
        · exact hg_le i (Finset.mem_range.2 hiL)
        · exact Nat.zero_le _
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        have hg0 : ∀ i ∈ Finset.range L, g i = 0 := by
          intro i hi
          have h0 := congr_arg (fun n => n / p ^ i % p) hk0'
          rw [hk_dig i] at h0
          simpa [Finset.mem_range.1 hi] using h0
        have hsum0 : ∑ i ∈ Finset.range L, g i = 0 := Finset.sum_eq_zero hg0
        omega
      have hk_mod : k % (p - 1) = j % (p - 1) := by
        rw [hj_eq_d]
        have hp_mod : p ≡ 1 [MOD (p - 1)] :=
          ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
        have hgen : ∀ (m : ℕ) (f : ℕ → ℕ), (∑ i ∈ Finset.range m, f i * p ^ i) ≡
            (∑ i ∈ Finset.range m, f i) [MOD (p - 1)] := by
          intro m f
          induction m with
          | zero => simp [Nat.ModEq.refl]
          | succ m ihm =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            refine ihm.add ?_
            have hpow := hp_mod.pow m
            rw [one_pow] at hpow
            simpa using Nat.ModEq.mul_left (f m) hpow
        have hk_m : k ≡ digitSum p d - (p - 1) [MOD (p - 1)] := by
          rw [← hg_sum]; exact hgen L g
        have hd_m : d ≡ digitSum p d [MOD (p - 1)] := modEq_digitSum hp2 d
        have hsub_m : digitSum p d - (p - 1) ≡ digitSum p d [MOD (p - 1)] := by
          rw [Nat.ModEq]
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : p - 1 ≤ digitSum p d)]
          rw [Nat.add_mod_right]
        exact hk_m.trans (hsub_m.trans hd_m.symm)
      have hkj_eq := huniq k hk_le_d hk_pos hk_ndvd hk_mod
      rw [hj_eq_d] at hkj_eq
      have hdig_eq : ∀ i ∈ Finset.range L, g i = d / p ^ i % p := by
        intro i hi
        have h := congr_arg (fun n => n / p ^ i % p) hkj_eq
        rw [hk_dig i] at h
        simpa [Finset.mem_range.1 hi] using h
      have hsum_same : ∑ i ∈ Finset.range L, g i = digitSum p d := by
        rw [Finset.sum_congr rfl hdig_eq, hsum_d]
      omega
    · -- Subcase 2: exactly one nonzero digit of `j` -> `d = a * p ^ e` and `j = b * p ^ e`
      right
      have hcard1 : (digitPositions p j).card = 1 := by omega
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.1 hcard1
      have he_mem : e ∈ digitPositions p j := by rw [he_eq]; exact Finset.mem_singleton_self e
      have hj_e_pos : 1 ≤ j / p ^ e % p := by
        have := (mem_digitPositions_iff hp2 j e).1 he_mem; omega
      have hj_other_zero : ∀ i, i ≠ e → j / p ^ i % p = 0 := by
        intro i hie
        by_contra hne
        have himem : i ∈ digitPositions p j := (mem_digitPositions_iff hp2 j i).2 hne
        rw [he_eq, Finset.mem_singleton] at himem
        exact hie himem
      have hd_other_zero : ∀ i, i ≠ e → d / p ^ i % p = 0 := by
        intro i hie
        rw [← hno_swap e i hie.symm hj_e_pos, hj_other_zero i hie]
      have hval_single : ∀ n : ℕ, (∀ i, i ≠ e → n / p ^ i % p = 0) →
          n = (n / p ^ e % p) * p ^ e := by
        intro n hzero
        set M := max (Nat.digits p n).length (e + 1)
        have hbig : n = ∑ i ∈ Finset.range M, (n / p ^ i % p) * p ^ i := by
          conv_lhs => rw [eq_sum_digits_pow (b := p) n]
          have hcongr : ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0 * p ^ m =
              ∑ m ∈ Finset.range (Nat.digits p n).length, (n / p ^ m % p) * p ^ m :=
            Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
          rw [hcongr]
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi; push Not at hi
          rw [div_pow_eq_zero_of_digits_length_le hp2 n i hi, Nat.zero_mod, zero_mul]
        conv_lhs => rw [hbig]
        rw [Finset.sum_eq_single e]
        · intro i _ hie; rw [hzero i hie, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      refine ⟨e, j / p ^ e % p, d / p ^ e % p, hj_e_pos, hdig_le e, ?_,
        hval_single d hd_other_zero, hval_single j hj_other_zero⟩
      have := Nat.mod_lt (d / p ^ e) hp_pos; omega
  · -- Reverse direction of Step 2
    rintro (⟨rfl, hds_le⟩ | ⟨e, b, a, hb1, hba, hap, rfl, rfl⟩)
    · refine ⟨by rw [Nat.choose_self]; exact hp.out.not_dvd_one, fun k hk hk1 hndvd_k hmod => ?_⟩
      have hdig_le : ∀ i : ℕ, k / p ^ i % p ≤ j / p ^ i % p :=
        (not_dvd_choose_iff_digits_le j k).1 hndvd_k
      set M := max (Nat.digits p j).length (Nat.digits p k).length
      have hds_eq_sum : ∀ n : ℕ, (Nat.digits p n).length ≤ M →
          digitSum p n = ∑ i ∈ Finset.range M, n / p ^ i % p := by
        intro n hn
        rw [digitSum_eq_sum_range]
        have hcongr : ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0 =
            ∑ m ∈ Finset.range (Nat.digits p n).length, n / p ^ m % p :=
          Finset.sum_congr rfl fun m _ => digits_getD_eq_div_mod hp2 n m
        rw [hcongr]
        refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
        rw [Finset.mem_range] at hi; push Not at hi
        rw [div_pow_eq_zero_of_digits_length_le hp2 n i hi, Nat.zero_mod]
      have hds_k_le : digitSum p k ≤ digitSum p j := by
        rw [hds_eq_sum k (le_max_right _ _), hds_eq_sum j (le_max_left _ _)]
        exact Finset.sum_le_sum fun i _ => hdig_le i
      have hds_k_pos : 1 ≤ digitSum p k := by
        have hnz := nzDigits_pos_of_pos hp2 hk1
        rw [nzDigits_eq_card_digitPositions] at hnz
        obtain ⟨i, hi⟩ := Finset.card_pos.1 hnz
        have hi_pos : 1 ≤ k / p ^ i % p := by
          have := (mem_digitPositions_iff hp2 k i).1 hi; omega
        rw [hds_eq_sum k (le_max_right _ _)]
        have hi_lt : i < M := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) (le_max_right _ _)
        exact le_trans hi_pos (Finset.single_le_sum (f := fun i => k / p ^ i % p)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi_lt))
      have hds_mod : digitSum p k ≡ digitSum p j [MOD (p - 1)] :=
        (modEq_digitSum hp2 k).symm.trans ((Nat.ModEq.trans hmod (modEq_digitSum hp2 j)))
      have hds_eq : digitSum p k = digitSum p j := by
        have hdiff : (p - 1) ∣ (digitSum p j - digitSum p k) :=
          (Nat.modEq_iff_dvd' hds_k_le).1 hds_mod
        have hlt : digitSum p j - digitSum p k < p - 1 := by omega
        have h0 : digitSum p j - digitSum p k = 0 := Nat.eq_zero_of_dvd_of_lt hdiff hlt
        omega
      have hall_eq : ∀ i ∈ Finset.range M, k / p ^ i % p = j / p ^ i % p := by
        by_contra hall_not
        push Not at hall_not
        obtain ⟨i₀, hi₀, hne⟩ := hall_not
        have hlt_i0 : k / p ^ i₀ % p < j / p ^ i₀ % p := lt_of_le_of_ne (hdig_le i₀) hne
        have hlt_sum : ∑ i ∈ Finset.range M, k / p ^ i % p < ∑ i ∈ Finset.range M, j / p ^ i % p :=
          Finset.sum_lt_sum (fun i _ => hdig_le i) ⟨i₀, hi₀, hlt_i0⟩
        rw [← hds_eq_sum k (le_max_right _ _), ← hds_eq_sum j (le_max_left _ _)] at hlt_sum
        omega
      have hval_sum : ∀ n : ℕ, (Nat.digits p n).length ≤ M →
          n = ∑ i ∈ Finset.range M, (n / p ^ i % p) * p ^ i := by
        intro n hn
        conv_lhs => rw [eq_sum_digits_pow (b := p) n]
        have hcongr : ∑ m ∈ Finset.range (Nat.digits p n).length, (Nat.digits p n).getD m 0 * p ^ m =
            ∑ m ∈ Finset.range (Nat.digits p n).length, (n / p ^ m % p) * p ^ m :=
          Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
        rw [hcongr]
        refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
        rw [Finset.mem_range] at hi; push Not at hi
        rw [div_pow_eq_zero_of_digits_length_le hp2 n i hi, Nat.zero_mod, zero_mul]
      rw [hval_sum k (le_max_right _ _), hval_sum j (le_max_left _ _)]
      exact Finset.sum_congr rfl fun i hi => by rw [hall_eq i hi]
    · -- Case `d = a * p ^ e`, `j = b * p ^ e`, `1 ≤ b ≤ a ≤ p - 1`
      have hdig_mul_pow : ∀ (c i : ℕ), c < p → (c * p ^ e) / p ^ i % p = if i = e then c else 0 := by
        intro c i hc
        rcases lt_trichotomy i e with hlt | rfl | hgt
        · have hsplit : p ^ e = p ^ i * p ^ (e - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          rw [hsplit, ← mul_assoc, mul_comm c (p ^ i), mul_assoc,
            Nat.mul_div_cancel_left _ (Nat.pow_pos hp_pos)]
          have hp_dvd : p ∣ c * p ^ (e - i) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) c
          simp [ne_of_lt hlt, Nat.mod_eq_zero_of_dvd hp_dvd]
        · rw [Nat.mul_div_cancel _ (Nat.pow_pos hp_pos), Nat.mod_eq_of_lt hc]
          simp
        · have hlt_pow : c * p ^ e < p ^ i := by
            have h1 : p ^ (e + 1) ≤ p ^ i := Nat.pow_le_pow_right hp_pos hgt
            calc c * p ^ e < p * p ^ e := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hp_pos)
              _ = p ^ (e + 1) := (pow_succ' p e).symm
              _ ≤ p ^ i := h1
          rw [Nat.div_eq_of_lt hlt_pow]
          simp [ne_of_gt hgt]
      have hndvd_j : ¬ p ∣ (a * p ^ e).choose (b * p ^ e) := by
        rw [not_dvd_choose_iff_digits_le]
        intro i
        rw [hdig_mul_pow b i (by omega), hdig_mul_pow a i (by omega)]
        split_ifs <;> omega
      refine ⟨hndvd_j, fun k hk hk1 hndvd_k hmod => ?_⟩
      have hdig_le : ∀ i : ℕ, k / p ^ i % p ≤ (a * p ^ e) / p ^ i % p :=
        (not_dvd_choose_iff_digits_le _ k).1 hndvd_k
      have hk_other0 : ∀ i, i ≠ e → k / p ^ i % p = 0 := by
        intro i hie
        have := hdig_le i
        rw [hdig_mul_pow a i (by omega)] at this
        simp only [hie, ↓reduceIte] at this
        omega
      set c := k / p ^ e % p
      have hc_le_a : c ≤ a := by
        have := hdig_le e
        rw [hdig_mul_pow a e (by omega)] at this
        simpa using this
      have hk_eq : k = c * p ^ e := by
        set M := max (Nat.digits p k).length (e + 1)
        have hbig : k = ∑ i ∈ Finset.range M, (k / p ^ i % p) * p ^ i := by
          conv_lhs => rw [eq_sum_digits_pow (b := p) k]
          have hcongr : ∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0 * p ^ m =
              ∑ m ∈ Finset.range (Nat.digits p k).length, (k / p ^ m % p) * p ^ m :=
            Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
          rw [hcongr]
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi; push Not at hi
          rw [div_pow_eq_zero_of_digits_length_le hp2 k i hi, Nat.zero_mod, zero_mul]
        rw [hbig, Finset.sum_eq_single e]
        · intro i _ hie; rw [hk_other0 i hie, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      have hc_pos : 1 ≤ c := by
        by_contra hc0
        have : c = 0 := by omega
        rw [this, zero_mul] at hk_eq
        omega
      have hp_mod : p ^ e ≡ 1 [MOD (p - 1)] := by
        have h1 : p ≡ 1 [MOD (p - 1)] :=
          ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
        simpa using h1.pow e
      have hcb_mod : c ≡ b [MOD (p - 1)] := by
        have hcm : c * p ^ e ≡ c [MOD (p - 1)] := by simpa using Nat.ModEq.mul_left c hp_mod
        have hbm : b * p ^ e ≡ b [MOD (p - 1)] := by simpa using Nat.ModEq.mul_left b hp_mod
        rw [hk_eq] at hmod
        exact hcm.symm.trans (Nat.ModEq.trans hmod hbm)
      have hcb_eq : c = b := by
        rcases le_total c b with hle | hle
        · have hdvd : (p - 1) ∣ (b - c) := (Nat.modEq_iff_dvd' hle).1 hcb_mod
          have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          omega
        · have hdvd : (p - 1) ∣ (c - b) := (Nat.modEq_iff_dvd' hle).1 hcb_mod.symm
          have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          omega
      rw [hk_eq, hcb_eq]

/-- Dual `ZMod p` monomial-isolation corollary of Bonus Theorem F:
over `ZMod p`, a nonzero monomial isolator for `U^{d-j} X^j` exists iff `j = 0`,
`j = d ∧ digitSum p d ≤ p - 1`, or `d = a * p^e ∧ j = b * p^e` with `1 ≤ b ≤ a ≤ p - 1`. -/
theorem exists_monomialIsolator_zmod_prime_iff {p d j : ℕ} [hp : Fact p.Prime] (hj : j ≤ d) :
    (∃ (γ : ZMod p) (A : Finset (ZMod p)) (w : ZMod p → ZMod p),
      γ ≠ 0 ∧ IsMonomialIsolator d j γ A w) ↔
      j = 0 ∨ (j = d ∧ digitSum p d ≤ p - 1) ∨
        ∃ e b a : ℕ, 1 ≤ b ∧ b ≤ a ∧ a ≤ p - 1 ∧ d = a * p ^ e ∧ j = b * p ^ e := by
  rw [← jPinned_fixedDivisor_eq_zero_iff (p := p) hj]
  constructor
  · rintro ⟨γ, A, w, hγne, hiso⟩ c hcj
    by_contra hall
    push Not at hall
    have hpair := isMonomialIsolator_pair_binomPoly hj hiso (fun k => (c k : ZMod p))
    have hval0 : ∀ a : ZMod p,
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ZMod p) * (c k : ZMod p) * a ^ k = 0 := by
      intro a
      rcases ZMod.intCast_surjective a with ⟨x, rfl⟩
      have hcast :
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ZMod p) * (c k : ZMod p) * (x : ZMod p) ^ k =
          ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k : ℤ) : ZMod p) := by
        push_cast; rfl
      rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hall x
    have h0 : (c j : ZMod p) * γ = 0 := by
      rw [← hpair]
      exact Finset.sum_eq_zero fun a _ => by rw [hval0 a, mul_zero]
    rcases mul_eq_zero.1 h0 with hcj0 | hγ0
    · exact hcj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hcj0)
    · exact hγne hγ0
  · intro hno_van
    rw [jPinned_fixedDivisor_eq_zero_iff (p := p) hj] at hno_van
    rcases hno_van with rfl | ⟨rfl, hds⟩ | ⟨e, b, a, hb1, hba, hap, rfl, rfl⟩
    · -- `j = 0`: `A = {0}`, `w 0 = 1`, `γ = 1`
      refine ⟨1, {0}, fun _ => 1, one_ne_zero, ?_, ?_⟩
      · intro k _ hk0
        simp [zero_pow hk0]
      · simp
    · -- `j = d ∧ digitSum p d ≤ p - 1`: directly from `DISC-0032` (`exists_nonzero_shiftAnnihilator_zmod_prime_iff`)!
      obtain ⟨γ, A, w, hγne, hSA⟩ :=
        (exists_nonzero_shiftAnnihilator_zmod_prime_iff (p := p) (d := j)).2 hds
      refine ⟨γ, A, w, hγne, ?_, ?_⟩
      · intro k hk hkj
        exact hSA.1 k (by have := Finset.mem_range.1 hk; omega)
      · simpa using hSA.2
    · -- `d = a * p ^ e`, `j = b * p ^ e` with `1 ≤ b ≤ a ≤ p - 1`:
      -- use explicit weight `w(x) = x^{p - 1 - b}` on `𝔽_p^\times`, with `w(0) = 1` if `b = p - 1` else `0`!
      have hp_pos : 0 < p := hp.out.pos
      have hp2 : 2 ≤ p := hp.out.two_le
      let A : Finset (ZMod p) := Finset.univ
      let w : ZMod p → ZMod p := fun x =>
        if x = 0 then (if b = p - 1 then 1 else 0) else x ^ (p - 1 - b)
      have hpow_sum : ∀ k : ℕ, 1 ≤ k →
          ∑ x ∈ A, w x * x ^ k = if (p - 1) ∣ (p - 1 - b + k) then (-1 : ZMod p) else 0 := by
        intro k hk1
        have hpos : 0 < p - 1 - b + k := by omega
        have hsum_univ : ∑ x ∈ A, w x * x ^ k = ∑ x : ZMod p, x ^ (p - 1 - b + k) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [w]
          by_cases hx0 : x = 0
          · subst hx0
            simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : p - 1 - b + k ≠ 0)]
          · simp only [hx0, ↓reduceIte, pow_add]
        rw [hsum_univ, zmod_sum_pow_eq]
        simp [hpos]
      have hsum_zero : ∑ x ∈ A, w x * x ^ 0 = 0 := by
        simp only [pow_zero, mul_one]
        dsimp only [A, w]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
            (if x = 0 then (if b = p - 1 then (1 : ZMod p) else 0) else x ^ (p - 1 - b)) =
            ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1 - b) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ 0 := (Finset.mem_erase.1 hx).1
          simp [hne]
        rw [hrest]
        by_cases hbp : b = p - 1
        · simp only [hbp, ↓reduceIte, Nat.sub_self, pow_zero, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
            nsmul_eq_mul, mul_one]
          have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
            have h1 : ((p - 1 + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [Nat.sub_add_cancel hp_pos]
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [hcast, add_neg_cancel]
        · simp only [hbp, ↓reduceIte, zero_add]
          have hexp_pos : 0 < p - 1 - b := by omega
          have hexp_lt : p - 1 - b < p - 1 := by omega
          have hadd0 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1 - b) =
              ∑ x : ZMod p, x ^ (p - 1 - b) := by
            rw [← Finset.add_sum_erase Finset.univ (fun x : ZMod p => x ^ (p - 1 - b))
              (Finset.mem_univ 0), zero_pow (by omega), zero_add]
          rw [hadd0, zmod_sum_pow_eq]
          have hndvd : ¬ (p - 1) ∣ (p - 1 - b) := Nat.not_dvd_of_pos_of_lt hexp_pos hexp_lt
          simp [hndvd]
      have hdig_mul_pow : ∀ (c i : ℕ), c < p → (c * p ^ e) / p ^ i % p = if i = e then c else 0 := by
        intro c i hc
        rcases lt_trichotomy i e with hlt | rfl | hgt
        · have hsplit : p ^ e = p ^ i * p ^ (e - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          rw [hsplit, ← mul_assoc, mul_comm c (p ^ i), mul_assoc,
            Nat.mul_div_cancel_left _ (Nat.pow_pos hp_pos)]
          have hp_dvd : p ∣ c * p ^ (e - i) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) c
          simp [ne_of_lt hlt, Nat.mod_eq_zero_of_dvd hp_dvd]
        · rw [Nat.mul_div_cancel _ (Nat.pow_pos hp_pos), Nat.mod_eq_of_lt hc]; simp
        · have hlt_pow : c * p ^ e < p ^ i := by
            have h1 : p ^ (e + 1) ≤ p ^ i := Nat.pow_le_pow_right hp_pos hgt
            calc c * p ^ e < p * p ^ e := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hp_pos)
              _ = p ^ (e + 1) := (pow_succ' p e).symm
              _ ≤ p ^ i := h1
          rw [Nat.div_eq_of_lt hlt_pow]; simp [ne_of_gt hgt]
      have hp_mod : p ^ e ≡ 1 [MOD (p - 1)] := by
        have h1 : p ≡ 1 [MOD (p - 1)] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 dvd_rfl).symm
        simpa using h1.pow e
      have hndvd_b : ¬ p ∣ (a * p ^ e).choose (b * p ^ e) := by
        rw [not_dvd_choose_iff_digits_le]
        intro i; rw [hdig_mul_pow b i (by omega), hdig_mul_pow a i (by omega)]
        split_ifs <;> omega
      have hsum_b : ∑ x ∈ A, w x * x ^ (b * p ^ e) = (-1 : ZMod p) := by
        rw [hpow_sum (b * p ^ e) (Nat.mul_pos hb1 (Nat.pow_pos hp_pos))]
        have hdvd : (p - 1) ∣ (p - 1 - b + b * p ^ e) := by
          have h1 : b * p ^ e ≡ b [MOD (p - 1)] := by simpa using Nat.ModEq.mul_left b hp_mod
          have h2 : p - 1 - b + b * p ^ e ≡ p - 1 - b + b [MOD (p - 1)] := h1.add_left _
          rw [Nat.sub_add_cancel (by omega)] at h2
          exact Nat.dvd_of_mod_eq_zero (Eq.trans h2 (Nat.mod_self _))
        simp [hdvd]
      refine ⟨-((a * p ^ e).choose (b * p ^ e) : ZMod p), A, w, ?_, ?_, ?_⟩
      · intro h0
        have h1 : ((a * p ^ e).choose (b * p ^ e) : ZMod p) = 0 := neg_eq_zero.1 h0
        exact hndvd_b ((ZMod.natCast_eq_zero_iff _ p).1 h1)
      · intro k hk hkb
        by_cases hk0 : k = 0
        · subst hk0; rw [hsum_zero, mul_zero]
        · by_cases hdk : p ∣ (a * p ^ e).choose k
          · rw [(ZMod.natCast_eq_zero_iff _ p).2 hdk, zero_mul]
          · rw [hpow_sum k (Nat.pos_of_ne_zero hk0)]
            have hnot_dvd : ¬ (p - 1) ∣ (p - 1 - b + k) := by
              intro hdvd
              have hdig_le := (not_dvd_choose_iff_digits_le (a * p ^ e) k).1 hdk
              have hk_other0 : ∀ i, i ≠ e → k / p ^ i % p = 0 := by
                intro i hie
                have := hdig_le i
                rw [hdig_mul_pow a i (by omega)] at this
                simp only [hie, ↓reduceIte] at this
                omega
              set c := k / p ^ e % p
              have hc_le_a : c ≤ a := by
                have := hdig_le e; rw [hdig_mul_pow a e (by omega)] at this; simpa using this
              have hk_eq : k = c * p ^ e := by
                set M := max (Nat.digits p k).length (e + 1)
                have hbig : k = ∑ i ∈ Finset.range M, (k / p ^ i % p) * p ^ i := by
                  conv_lhs => rw [eq_sum_digits_pow (b := p) k]
                  have hcongr : ∑ m ∈ Finset.range (Nat.digits p k).length, (Nat.digits p k).getD m 0 * p ^ m =
                      ∑ m ∈ Finset.range (Nat.digits p k).length, (k / p ^ m % p) * p ^ m :=
                    Finset.sum_congr rfl fun m _ => by rw [digits_getD_eq_div_mod hp2]
                  rw [hcongr]
                  refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
                  rw [Finset.mem_range] at hi; push Not at hi
                  rw [div_pow_eq_zero_of_digits_length_le hp2 k i hi, Nat.zero_mod, zero_mul]
                conv_lhs => rw [hbig]
                rw [Finset.sum_eq_single e]
                · intro i _ hie; rw [hk_other0 i hie, zero_mul]
                · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
              have hc_pos : 1 ≤ c := by
                by_contra hc0
                have hc0' : c = 0 := by omega
                rw [hc0', zero_mul] at hk_eq
                exact hk0 hk_eq
              have hcm : k ≡ c [MOD (p - 1)] := by
                rw [hk_eq]; simpa using Nat.ModEq.mul_left c hp_mod
              have hcb_mod : c ≡ b [MOD (p - 1)] := by
                have h1 : p - 1 - b + k ≡ p - 1 - b + c [MOD (p - 1)] := hcm.add_left _
                have h2 : (p - 1 - b + k) % (p - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
                have h3 : (p - 1 - b + c) % (p - 1) = 0 := Eq.trans h1.symm h2
                have h4 : (p - 1) ∣ (p - 1 - b + c) := Nat.dvd_of_mod_eq_zero h3
                rcases le_total c b with hle | hle
                · have : p - 1 - b + c = (p - 1) - (b - c) := by omega
                  have hbc_lt : b - c < p - 1 := by omega
                  have hbc0 : b - c = 0 := by
                    have hdvd' : (p - 1) ∣ (b - c) := by
                      have hadd : (p - 1 - b + c) + (b - c) = p - 1 := by omega
                      exact (Nat.dvd_add_right h4).1 (hadd.symm ▸ dvd_rfl)
                    exact Nat.eq_zero_of_dvd_of_lt hdvd' hbc_lt
                  have : c = b := by omega
                  rw [this]
                · have hadd : (p - 1) + (c - b) = p - 1 - b + c := by omega
                  have hcb_dvd : (p - 1) ∣ (c - b) := (Nat.dvd_add_right dvd_rfl).1 (hadd ▸ h4)
                  have hcb0 : c - b = 0 := Nat.eq_zero_of_dvd_of_lt hcb_dvd (by omega)
                  have : c = b := by omega
                  rw [this]
              have hcb_eq : c = b := by
                rcases le_total c b with hle | hle
                · have hdvd' : (p - 1) ∣ (b - c) := (Nat.modEq_iff_dvd' hle).1 hcb_mod
                  have h0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega); omega
                · have hdvd' : (p - 1) ∣ (c - b) := (Nat.modEq_iff_dvd' hle).1 hcb_mod.symm
                  have h0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega); omega
              exact hkb (by rw [hk_eq, hcb_eq])
            simp [hnot_dvd]
      · rw [hsum_b]; ring

/-! ## Section 9: Kernel-Checked Concrete Certifications (`d = 0..6`, Zero `decide` / `native_decide`) -/

private lemma nzDigits_of_lt_eq {p n : ℕ} (hn : 0 < n) (hlt : n < p) :
    nzDigits p n = 1 := by
  unfold nzDigits
  rw [Nat.digits_of_lt p n (by omega) hlt]
  simp [Nat.ne_of_gt hn]

private lemma nzDigits_step_eq {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    nzDigits p n = (if n % p = 0 then 0 else 1) + nzDigits p (n / p) := by
  unfold nzDigits
  rw [Nat.digits_def' (by omega) hn, List.filter_cons]
  by_cases h0 : n % p = 0
  · simp [h0]
  · simp [h0, add_comm]

private lemma padicValNat_eq_of_pow_mul' {p n k u : ℕ} [hp : Fact p.Prime]
    (h : n = p ^ k * u) (hu : ¬ p ∣ u) :
    padicValNat p n = k := by
  have hu_ne : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero p)
  rw [h, padicValNat_mul' (pow_ne_zero k hp.out.ne_zero) hu_ne,
    padicValNat_prime_pow' (p := p) k]
  have hu0 : padicValNat p u = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hu
  omega

private lemma prime_filter_range_1 : (Finset.range 1).filter Nat.Prime = ∅ := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  rintro ⟨hq, hp⟩
  interval_cases q
  exact Nat.not_prime_zero hp

private lemma prime_filter_range_2 : (Finset.range 2).filter Nat.Prime = ∅ := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  rintro ⟨hq, hp⟩
  interval_cases q
  · exact Nat.not_prime_zero hp
  · exact Nat.not_prime_one hp

private lemma prime_filter_range_3 : (Finset.range 3).filter Nat.Prime = {2} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hp⟩
    interval_cases q
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · rfl
  · rintro rfl; exact ⟨by omega, Nat.prime_two⟩

private lemma prime_filter_range_4 : (Finset.range 4).filter Nat.Prime = {2, 3} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hp⟩
    interval_cases q
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, Nat.prime_three⟩

private lemma not_prime_four : ¬ Nat.Prime 4 := by
  intro h
  have h2 := h.eq_one_or_self_of_dvd 2 (by norm_num)
  omega

private lemma not_prime_six : ¬ Nat.Prime 6 := by
  intro h
  have h2 := h.eq_one_or_self_of_dvd 2 (by norm_num)
  omega

private lemma prime_filter_range_5 : (Finset.range 5).filter Nat.Prime = {2, 3} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hp⟩
    interval_cases q
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp not_prime_four
  · rintro (rfl | rfl)
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, Nat.prime_three⟩

private lemma prime_filter_range_6 : (Finset.range 6).filter Nat.Prime = {2, 3, 5} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hp⟩
    interval_cases q
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp not_prime_four
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, Nat.prime_three⟩
    · exact ⟨by omega, Nat.prime_five⟩

private lemma prime_filter_range_7 : (Finset.range 7).filter Nat.Prime = {2, 3, 5} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hp⟩
    interval_cases q
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp not_prime_four
    · exact Or.inr (Or.inr rfl)
    · exact absurd hp not_prime_six
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, Nat.prime_three⟩
    · exact ⟨by omega, Nat.prime_five⟩

private lemma nzDigits_2_3 : nzDigits 2 3 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega)]
  norm_num [nzDigits_of_lt_eq]

private lemma nzDigits_2_4 : nzDigits 2 4 = 1 := by
  simpa using nzDigits_mul_pow (p := 2) (c := 1) (by omega) (by omega) (by omega) 2

private lemma nzDigits_2_5 : nzDigits 2 5 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 5 % 2 = 1 by norm_num, show 5 / 2 = 2 by norm_num,
    nzDigits_step_eq (by omega) (by omega),
    show 2 % 2 = 0 by norm_num, show 2 / 2 = 1 by norm_num,
    nzDigits_of_lt_eq (by omega) (by omega)]
  norm_num

private lemma nzDigits_2_6 : nzDigits 2 6 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 6 % 2 = 0 by norm_num, show 6 / 2 = 3 by norm_num, nzDigits_2_3]
  norm_num

private lemma nzDigits_2_7 : nzDigits 2 7 = 3 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 7 % 2 = 1 by norm_num, show 7 / 2 = 3 by norm_num, nzDigits_2_3]
  norm_num

private lemma nzDigits_3_4 : nzDigits 3 4 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 4 % 3 = 1 by norm_num, show 4 / 3 = 1 by norm_num,
    nzDigits_of_lt_eq (by omega) (by omega)]
  norm_num

private lemma nzDigits_3_5 : nzDigits 3 5 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 5 % 3 = 2 by norm_num, show 5 / 3 = 1 by norm_num,
    nzDigits_of_lt_eq (by omega) (by omega)]
  norm_num

private lemma nzDigits_3_6 : nzDigits 3 6 = 1 := by
  simpa using nzDigits_mul_pow (p := 3) (c := 2) (by omega) (by omega) (by omega) 1

private lemma nzDigits_3_7 : nzDigits 3 7 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 7 % 3 = 1 by norm_num, show 7 / 3 = 2 by norm_num,
    nzDigits_of_lt_eq (by omega) (by omega)]
  norm_num

private lemma nzDigits_5_6 : nzDigits 5 6 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 6 % 5 = 1 by norm_num, show 6 / 5 = 1 by norm_num,
    nzDigits_of_lt_eq (by omega) (by omega)]
  norm_num

private lemma nzDigits_5_7 : nzDigits 5 7 = 2 := by
  rw [nzDigits_step_eq (by omega) (by omega),
    show 7 % 5 = 2 by norm_num, show 7 / 5 = 1 by norm_num,
    nzDigits_of_lt_eq (by omega) (by omega)]
  norm_num

/-- Concrete exact evaluations of `stirlingBinomExcess d = L(d)` for `d = 0..6`. -/
theorem stirlingBinomExcess_0 : stirlingBinomExcess 0 = 1 := by
  unfold stirlingBinomExcess; rw [prime_filter_range_1, Finset.prod_empty]

theorem stirlingBinomExcess_1 : stirlingBinomExcess 1 = 1 := by
  unfold stirlingBinomExcess; rw [prime_filter_range_2, Finset.prod_empty]

theorem stirlingBinomExcess_2 : stirlingBinomExcess 2 = 2 := by
  unfold stirlingBinomExcess
  rw [prime_filter_range_3, Finset.prod_singleton, nzDigits_2_3]
  norm_num

theorem stirlingBinomExcess_3 : stirlingBinomExcess 3 = 3 := by
  unfold stirlingBinomExcess
  rw [prime_filter_range_4, Finset.prod_pair (by omega), nzDigits_2_4, nzDigits_3_4]
  norm_num

theorem stirlingBinomExcess_4 : stirlingBinomExcess 4 = 6 := by
  unfold stirlingBinomExcess
  rw [prime_filter_range_5, Finset.prod_pair (by omega), nzDigits_2_5, nzDigits_3_5]
  norm_num

theorem stirlingBinomExcess_5 : stirlingBinomExcess 5 = 10 := by
  unfold stirlingBinomExcess
  have hnot2 : (2 : ℕ) ∉ ({3, 5} : Finset ℕ) := by simp
  rw [prime_filter_range_6, Finset.prod_insert hnot2, Finset.prod_pair (by omega),
    nzDigits_2_6, nzDigits_3_6, nzDigits_5_6]
  norm_num

theorem stirlingBinomExcess_6 : stirlingBinomExcess 6 = 60 := by
  unfold stirlingBinomExcess
  have hnot2 : (2 : ℕ) ∉ ({3, 5} : Finset ℕ) := by simp
  rw [prime_filter_range_7, Finset.prod_insert hnot2, Finset.prod_pair (by omega),
    nzDigits_2_7, nzDigits_3_7, nzDigits_5_7]
  norm_num

/-- Concrete Farhi (2009) binomial LCM evaluations at `d = 4` (`= 12`), witnessing strict
separation from `stirlingBinomExcess 4 = 6` and Luschny's `PowLaguerre` `RowLcm(4) = 288`. -/
theorem lcm_choose_4 : (Finset.range 5).lcm (fun k => Nat.choose 4 k) = 12 := by
  have hr : Finset.range 5 = {0, 1, 2, 3, 4} := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hr, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_insert,
    Finset.lcm_singleton]
  norm_num [Nat.choose]
  rfl

theorem farhi_lcm_4 : (Finset.Icc 1 4).lcm (fun k => k * Nat.choose 4 k) = 12 := by
  have hr : Finset.Icc 1 4 = {1, 2, 3, 4} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hr, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton]
  norm_num [Nat.choose]
  rfl

theorem stirlingBinomExcess_4_lt_lcm_choose_4 :
    stirlingBinomExcess 4 < (Finset.range 5).lcm (fun k => Nat.choose 4 k) := by
  rw [stirlingBinomExcess_4, lcm_choose_4]
  omega

/-- Concrete exact evaluations of `globalPrimBinomFixedDivisor d = D_prim^*(d)` for `d = 0..6`. -/
theorem globalPrimBinomFixedDivisor_0 : globalPrimBinomFixedDivisor 0 = 1 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_0]; norm_num

theorem globalPrimBinomFixedDivisor_1 : globalPrimBinomFixedDivisor 1 = 1 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_1]; norm_num

theorem globalPrimBinomFixedDivisor_2 : globalPrimBinomFixedDivisor 2 = 4 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_2]; norm_num [Nat.factorial]

theorem globalPrimBinomFixedDivisor_3 : globalPrimBinomFixedDivisor 3 = 18 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_3]; norm_num [Nat.factorial]

theorem globalPrimBinomFixedDivisor_4 : globalPrimBinomFixedDivisor 4 = 144 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_4]; norm_num [Nat.factorial]

theorem globalPrimBinomFixedDivisor_5 : globalPrimBinomFixedDivisor 5 = 1200 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_5]; norm_num [Nat.factorial]

theorem globalPrimBinomFixedDivisor_6 : globalPrimBinomFixedDivisor 6 = 43200 := by
  unfold globalPrimBinomFixedDivisor; rw [stirlingBinomExcess_6]; norm_num [Nat.factorial]

/-- Strict separation at `d = 4` between `D_prim^*(4) = 144` and Luschny's `PowLaguerre`
`RowLcm(4) = 4! * lcm_{k ≤ 4} C(4, k) = 288`. -/
theorem globalPrimBinomFixedDivisor_4_lt_powLaguerre_4 :
    globalPrimBinomFixedDivisor 4 <
      Nat.factorial 4 * (Finset.range 5).lcm (fun k => Nat.choose 4 k) := by
  rw [globalPrimBinomFixedDivisor_4, lcm_choose_4]
  norm_num [Nat.factorial]

/-- Concrete exact evaluations of `primitiveFixedDivisorExp p d = P_p(d)` for small `(p, d)`. -/
theorem primitiveFixedDivisorExp_2_0 : primitiveFixedDivisorExp 2 0 = 0 := by
  rw [primitiveFixedDivisorExp_two_eq]; omega

theorem primitiveFixedDivisorExp_2_1 : primitiveFixedDivisorExp 2 1 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [primitiveFixedDivisorExp_two_eq,
    padicValNat_eq_of_pow_mul' (p := 2) (n := 2) (k := 1) (u := 1) (by norm_num) (by omega)]

theorem primitiveFixedDivisorExp_2_2 : primitiveFixedDivisorExp 2 2 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [primitiveFixedDivisorExp_two_eq,
    padicValNat_eq_of_pow_mul' (p := 2) (n := 3) (k := 0) (u := 3) (by norm_num) (by omega)]

theorem primitiveFixedDivisorExp_2_3 : primitiveFixedDivisorExp 2 3 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [primitiveFixedDivisorExp_two_eq,
    padicValNat_eq_of_pow_mul' (p := 2) (n := 4) (k := 2) (u := 1) (by norm_num) (by omega)]

theorem primitiveFixedDivisorExp_2_4 : primitiveFixedDivisorExp 2 4 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [primitiveFixedDivisorExp_two_eq,
    padicValNat_eq_of_pow_mul' (p := 2) (n := 5) (k := 0) (u := 5) (by norm_num) (by omega)]

theorem primitiveFixedDivisorExp_2_5 : primitiveFixedDivisorExp 2 5 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [primitiveFixedDivisorExp_two_eq,
    padicValNat_eq_of_pow_mul' (p := 2) (n := 6) (k := 1) (u := 3) (by norm_num) (by omega)]

theorem primitiveFixedDivisorExp_2_6 : primitiveFixedDivisorExp 2 6 = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [primitiveFixedDivisorExp_two_eq,
    padicValNat_eq_of_pow_mul' (p := 2) (n := 7) (k := 0) (u := 7) (by norm_num) (by omega)]

theorem primitiveFixedDivisorExp_3_3 : primitiveFixedDivisorExp 3 3 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold primitiveFixedDivisorExp
  rw [show Nat.factorial 3 = 6 by norm_num [Nat.factorial],
    padicValNat_eq_of_pow_mul' (p := 3) (n := 6) (k := 1) (u := 2) (by norm_num) (by omega),
    nzDigits_3_4]

theorem primitiveFixedDivisorExp_3_4 : primitiveFixedDivisorExp 3 4 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold primitiveFixedDivisorExp
  rw [show Nat.factorial 4 = 24 by norm_num [Nat.factorial],
    padicValNat_eq_of_pow_mul' (p := 3) (n := 24) (k := 1) (u := 8) (by norm_num) (by omega),
    nzDigits_3_5]

theorem primitiveFixedDivisorExp_3_5 : primitiveFixedDivisorExp 3 5 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold primitiveFixedDivisorExp
  rw [show Nat.factorial 5 = 120 by norm_num [Nat.factorial],
    padicValNat_eq_of_pow_mul' (p := 3) (n := 120) (k := 1) (u := 40) (by norm_num) (by omega),
    nzDigits_3_6]

theorem primitiveFixedDivisorExp_3_6 : primitiveFixedDivisorExp 3 6 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold primitiveFixedDivisorExp
  rw [show Nat.factorial 6 = 720 by norm_num [Nat.factorial],
    padicValNat_eq_of_pow_mul' (p := 3) (n := 720) (k := 2) (u := 80) (by norm_num) (by omega),
    nzDigits_3_7]

theorem primitiveFixedDivisorExp_5_5 : primitiveFixedDivisorExp 5 5 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  unfold primitiveFixedDivisorExp
  rw [show Nat.factorial 5 = 120 by norm_num [Nat.factorial],
    padicValNat_eq_of_pow_mul' (p := 5) (n := 120) (k := 1) (u := 24) (by norm_num) (by omega),
    nzDigits_5_6]

theorem primitiveFixedDivisorExp_5_6 : primitiveFixedDivisorExp 5 6 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  unfold primitiveFixedDivisorExp
  rw [show Nat.factorial 6 = 720 by norm_num [Nat.factorial],
    padicValNat_eq_of_pow_mul' (p := 5) (n := 720) (k := 1) (u := 144) (by norm_num) (by omega),
    nzDigits_5_7]

end MathDiscovery.PrimitiveBinomFixedDivisor
