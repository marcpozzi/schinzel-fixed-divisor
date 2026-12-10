import MathDiscovery.FrobeniusShiftAnnihilator
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace MathDiscovery.PrimePowerShiftPrecision

open scoped BigOperators
open Finset Polynomial
open MathDiscovery.FrobeniusShiftAnnihilator

/-!
# Prime-Power Shift-Annihilator First-Precision & Extremal Binomially-Constrained Fixed-Divisor Theorem

Formalizes the chained autonomous discovery **`DISC-0032` (`CAND-0242`)**, extending
`MathDiscovery.FrobeniusShiftAnnihilator` (`DISC-0029`) to **all primes `p` (both odd `p` and
`p = 2`), all degrees `d : ℕ` (including `d = 0`), and all prime-power moduli `ZMod (p ^ m)`
(including `m = 0`)**.

## Main Results

Let `r = excessRadixSum p d` be the sum remaining after deleting the largest
`min (p - 1) (digitSum p d)` place-value summands from the base-`p` multiset expansion of `d`, and
let `E_p(d) = shiftPrecisionExp p d = r + v_p(r!) = v_p((p * r)!)` (proved equal via Legendre's
formula in `shiftPrecisionExp_eq_padicValNat_factorial`).

1. **Exact Prime-Power First-Precision Threshold** (`exists_nonzero_shiftAnnihilator_zmod_pow_iff`):
   For every prime `p`, every `d : ℕ`, and every `m : ℕ`, there exists a degree-`d`
   shift-annihilator over `ZMod (p ^ m)` with nonzero target `γ ≠ 0` if and only if
   `shiftPrecisionExp p d + 1 ≤ m`.
2. **Bivariate Homogeneous `MvPolynomial (Fin 2)` Equivalence**
   (`exists_nonzero_mvPolynomial_shift_identity_zmod_pow_iff`):
   Equivalent characterization of the formal homogeneous identity
   `∑ a ∈ A, C (w a) * (X 0 + C a * X 1) ^ d = C γ * X 1 ^ d` with `γ ≠ 0` over `ZMod (p ^ m)`.
3. **Exact `p`-adic Extremal Fixed Divisor** (`binomPoly_fixedDivisor_padic_exact`):
   Among monic binomially constrained integer polynomials
   `F(X) = ∑ k ≤ d, d.choose k * c k * X ^ k` (`c d = 1`), the exact maximum `p`-adic fixed-divisor
   exponent over `x : ℤ` is `shiftPrecisionExp p d`.
4. **`p`-Local Vanishing Realization** (`exists_localization_vanishing_binomPoly`):
   Over the `p`-local subring `ℤ_(p) = pLocalSubring p ⊆ ℚ`, there exists a monic binomially
   normalized degree-`d` polynomial vanishing identically on `{0, 1, …, p * r - 1}` (not
   necessarily exclusively on that set: at `p = 2` with `r < B = 2 ^ ⌊log_2 d⌋`, the explicit
   product `L_B(X) * L_r(X - 1)` also vanishes at even integers `2 * r, …, 2 * B - 2`). Prime-to-`p`
   denominators in `ℤ_(p)` are genuinely necessary for this vanishing realization (e.g., at
   `p = 2, d = 3`, vanishing at `0, 1` forces `c 1 + c 2 = -1/3 ∉ ℤ`), while integer
   representatives modulo `p ^ E_p(d)` suffice for the integer fixed-divisor theorem.
5. **Global Simultaneous Fixed-Divisor Theorem via CRT** (`global_binomPoly_fixedDivisor_exact`):
   Globally across all primes simultaneously, `globalBinomFixedDivisor d = ∏_{p ≤ d prime} p ^ E_p(d)`
   (`> 0`, `globalBinomFixedDivisor_pos`) is achieved by a single monic binomially normalized
   integer polynomial, and every integer `D : ℕ` dividing all integer values of any such polynomial
   satisfies the strong divisibility maximality `D ∣ globalBinomFixedDivisor d`.
6. **Direct Recoveries & Concrete Certifications**:
   Exact recoveries of the `m = 1` (`ZMod p`) and `m = 2` (`ZMod (p ^ 2)`) thresholds from
   `MathDiscovery.FrobeniusShiftAnnihilator` (`shiftPrecisionExp_eq_zero_iff`,
   `shiftPrecisionExp_le_one_iff`, `exists_nonzero_shiftAnnihilator_zmod_prime_iff`,
   `exists_nonzero_shiftAnnihilator_zmod_sq_iff`), plus `native_decide`-free kernel-checked exact
   evaluations of `shiftPrecisionExp` and `globalBinomFixedDivisor`.

## Provenance & Four-Step Autonomous Discovery Chain

This theorem is the product of an explicit four-step discovery and formalization chain:

1. **Alexander S. Donahue (2026)** (`catalytic-register-frontiers`, Zenodo
   `10.5281/zenodo.24517198`): proved the prime-field digit-sum dichotomy (`thm:T1` /
   `t1_digit_sum_dichotomy`) for passive two-register catalytic powering.
2. **Gemini (`DISC-0029`, `MathDiscovery/FrobeniusShiftAnnihilator.lean`)**: defined
   `IsShiftAnnihilator`, proved the bivariate `MvPolynomial` characterization, the finite-field
   `𝔽_{p^r}` existence dichotomy, the polarized multilinear lower bound and rigid affine-subfield
   classification, the unit-target `ZMod (p ^ m)` theorem (`d < p` for `m ≥ 2`), and the exact
   3-tier `ZMod (p ^ 2)` Kummer–Fermat-quotient trichotomy separating non-unit nonzero targets from
   zero.
3. **Codex (GPT-6, `CAND-0242`, `experiments/codex-shift-precision/RESULT.md`, `check.py`,
   `OddDepth.lean`, `Exploration/CodexShiftPrecisionDual.lean`)**: autonomously formulated the
   question of the first precision admitting *any* nonzero constant target over `ZMod (p ^ m)`,
   discovered and gave a complete paper proof of the general base-`p` digit-truncation law
   `E_p(d) = r + v_p(r!) = v_p((p * r)!)`, the universal shift witness, the odd-`p` normalized
   step-`p` difference matrix and `𝔽_p[C_p]` unipotent orbit-independence lifting argument, the
   `p = 2` product `L_B(X) * L_r(X - 1)`, and the dual `p`-adic and CRT global fixed-divisor
   theorems, together with initial Lean 4 certifications of `relation_annihilates_target` and the
   `(p = 3, d = 16)` concrete case (`m = 5` obstruction and `m = 6` witness).
4. **Gemini (`DISC-0032`, `MathDiscovery/PrimePowerShiftPrecision.lean`)**: produced this complete,
   general, zero-`sorry` Lean 4 formalization covering all primes `p` (odd and `p = 2`), all
   `d : ℕ` (extending cleanly to `d = 0`), and all `m : ℕ` (including `m = 0`), replacing formal
   exponential generating functions and formal differential operators with elementary finite-sum
   recurrences (`aTwo` for `p = 2` and `bOdd` for odd `p`), strengthening CRT maximality to strong
   divisibility `D ∣ globalBinomFixedDivisor d`, adding `m = 1`/`m = 2` and bivariate
   `MvPolynomial` corollaries, and providing `native_decide`-free kernel-checked concrete
   certifications.

## Prior Art & Literature Attribution

Exhaustive cross-disciplinary prior-art auditing (`reviews/NOVELTY-AUDIT-DISC-0032.md`) across
fixed divisors, integer-valued polynomials, null polynomials modulo `p ^ m`, divided-power / Appell
polynomials, and catalytic register programs situates this work relative to:

- **K. Hensel (1896)**, *Über den grössten gemeinsamen Theiler aller Zahlen, welche durch eine
  ganze Function von `n` Veränderlichen darstellbar sind*, J. Reine Angew. Math. 116:350–356.
- **G. Pólya (1915)**, *Über ganzwertige ganze Funktionen*, Rend. Circ. Mat. Palermo 40:1–16
  (unrestricted monic fixed-divisor bound `d!`, contrasted with the non-monotone constrained law
  `D^*(d)`).
- **A. Ostrowski (1919)**, *Über ganzwertige Polynome in algebraischen Zahlkörpern*, J. Reine
  Angew. Math. 149:117–124.
- **A. J. Kempner (1921)**, *Polynomials and their residue systems*, Trans. Amer. Math. Soc.
  22:240–288; **I. Niven & L. J. Warren (1957)**, *A generalization of Fermat's theorem*, Proc.
  Amer. Math. Soc. 8:306–313; **L. Carlitz (1964)**, *Functions and polynomials (mod `p^n`)*, Acta
  Arith. 9:67–78; **G. Keller & F. R. Olson (1968)**, *Counting polynomial functions (mod `p^n`)*,
  Duke Math. J. 35:835–838; **D. Singmaster (1974)**, *On polynomial functions (mod `m`)*, J. Number
  Theory 6:345–352; **S. Frisch (1999)**, *Polynomial functions on finite commutative rings*, Lect.
  Notes Pure Appl. Math. 205:323–336 (classical null-polynomial ideals modulo `p ^ m`, contrasted
  with their intersection with the monic binomially normalized slice).
- **H. Gunji & D. L. McQuillan (1970)**, *On a class of ideals in an algebraic number field*,
  J. Number Theory 2:207–222.
- **P.-J. Cahen & J.-L. Chabert (1997)**, *Integer-Valued Polynomials*, Math. Surveys Monogr. 48,
  AMS.
- **M. Bhargava (1997, 1998, 2000)**, *`P`-orderings and polynomial functions on arbitrary subsets
  of Dedekind rings*, J. Reine Angew. Math. 490:101–127; *Generalized factorials and fixed divisors
  over subsets of a Dedekind domain*, J. Number Theory 72:67–75; *The factorial function and
  generalizations*, Amer. Math. Monthly 107:783–799.
- **A. Schinzel (2012, 2014)**, *Fixed divisors of polynomials*, Funct. Approx. Comment. Math.
  46:139–144; *On the fixed divisor of a binary form*, Math. Scand. 114:161–172
  (`doi:10.7146/math.scand.a-17104`, unconstrained primitive binary forms on `ℤ²`).
- **G. Peruginelli (2014)**, *Integral-valued polynomials over sets of algebraic integers of
  bounded degree*, J. Number Theory 137:241–255.
- **S. Prasad, K. Rajkumar & A. S. Reddy (2019)**, *A survey on fixed divisor*, Confluentes Math.
  11(1):29–52 (`doi:10.5802/cml.54`).
- **A. S. Donahue (2026)**, `catalytic-register-frontiers`, Zenodo `10.5281/zenodo.24517198`;
  **A. Vinciguerra (2026)**, `arXiv:2609.18692`; **H. Li & X. Liu (2026)**, `arXiv:2606.24349`;
  **L. Wang, H. Wu & S. Hu (2026)**, `arXiv:2604.21183`.
- **OEIS Status:** While `r_2(d) = d - 2 ^ ⌊log_2 d⌋` is classical (OEIS `A053645`), the derived
  sequences `E_2(d)`, `r_3(d)`, `E_3(d)`, `E_5(d)`, and `D^*(d) = globalBinomFixedDivisor d` are
  all absent from the OEIS as of 2026-12-09.

## Calibrated Novelty (`MASTERPLAN.md §12`)

- **Overall (`CAND-0242` / `DISC-0032`):** **`N3`** (apparently novel substantive mathematical
  result across all main claims; `N4` is strictly withheld pending external human specialist review
  in integer-valued polynomials / `p`-adic algebra).

## Open Problems

1. **Full valuation staircase:** Determine the minimum attainable `p`-adic valuation
   `v_p^{min}(d; ZMod (p ^ m))` of nonzero shift-annihilator targets `γ` for precisions
   `m > shiftPrecisionExp p d + 1`.
2. **Primitive non-monic constrained fixed divisors:** Characterize the extremal fixed divisor
   among primitive (`gcd(c_0, …, c_d) = 1`) non-monic binomially weighted integer polynomials.
3. **Minimal shift count:** Determine `t_min(d; ZMod (p ^ m))` (minimum cardinality `A.card`) for
   nonzero shift-annihilators at and above `m ≥ shiftPrecisionExp p d + 1`.
4. **Galois rings and binary forms:** Generalize the digit-truncation law `E_p(d)` to Galois rings
   `GR(p ^ m, e)` and to binomially constrained homogeneous binary forms evaluated on `ℤ²`.
-/

/-! ## Section 1: Digit-Deletion Excess `excessRadixSum` & Precision Exponent `shiftPrecisionExp` -/

/-- Expand each base-`p` digit `d_i` of `d` into `d_i` copies of `p ^ i`, ordered
non-decreasingly by place value. -/
def radixExpansionList (p d : ℕ) : List ℕ :=
  ((Nat.digits p d).zipIdx).flatMap fun x => List.replicate x.1 (p ^ x.2)

/-- The digit-deletion excess `r = excessRadixSum p d`: delete the largest
`min (p - 1) (digitSum p d)` entries from `radixExpansionList p d` (i.e. keep the first
`digitSum p d - (p - 1)` entries) and sum the remaining entries. -/
def excessRadixSum (p d : ℕ) : ℕ :=
  ((radixExpansionList p d).take (digitSum p d - (p - 1))).sum

/-- The exact shift-annihilator first-precision exponent `E_p(d) = r + v_p(r!)`. -/
def shiftPrecisionExp (p d : ℕ) : ℕ :=
  excessRadixSum p d + padicValNat p (Nat.factorial (excessRadixSum p d))

/-! ### Helper lemmas on `radixExpansionList` and prefix-sum digit splitting -/

private lemma flatMap_replicate_zipIdx_length (L : List ℕ) (p s : ℕ) :
    ((L.zipIdx s).flatMap fun x => List.replicate x.1 (p ^ x.2)).length = L.sum := by
  induction L generalizing s with
  | nil => simp
  | cons a t ih =>
    simp [List.zipIdx_cons, ih]

private lemma flatMap_replicate_zipIdx_sum (L : List ℕ) (p s : ℕ) :
    ((L.zipIdx s).flatMap fun x => List.replicate x.1 (p ^ x.2)).sum =
      ∑ i ∈ Finset.range L.length, L.getD i 0 * p ^ (s + i) := by
  induction L generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul,
      ih (s + 1), List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc, add_comm 1 i]

lemma radixExpansionList_length (p d : ℕ) :
    (radixExpansionList p d).length = digitSum p d := by
  unfold radixExpansionList digitSum
  exact flatMap_replicate_zipIdx_length (Nat.digits p d) p 0

lemma radixExpansionList_sum (p d : ℕ) :
    (radixExpansionList p d).sum = d := by
  unfold radixExpansionList
  rw [flatMap_replicate_zipIdx_sum]
  simp only [zero_add]
  exact (eq_sum_digits_pow (b := p) d).symm

private lemma flatMap_replicate_zipIdx_mem_ge {p : ℕ} (hp : 1 ≤ p) (L : List ℕ) (s : ℕ)
    {x : ℕ} (hx : x ∈ (L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)) :
    p ^ s ≤ x := by
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨⟨a, i⟩, hmem, hrep⟩
  have hle : s ≤ i := by
    have := List.mem_zipIdx hmem
    omega
  rw [List.mem_replicate] at hrep
  rw [hrep.2]
  exact Nat.pow_le_pow_right hp hle

private lemma flatMap_replicate_zipIdx_pairwise {p : ℕ} (hp : 1 ≤ p) (L : List ℕ) (s : ℕ) :
    ((L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).Pairwise (· ≤ ·) := by
  induction L generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih (s + 1), ?_⟩
    · rw [List.pairwise_replicate]
      exact Or.inr le_rfl
    · intro x hx y hy
      rw [List.mem_replicate] at hx
      rw [hx.2]
      exact le_trans (Nat.pow_le_pow_right hp (Nat.le_succ s))
        (flatMap_replicate_zipIdx_mem_ge hp t (s + 1) hy)

lemma radixExpansionList_pairwise {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (radixExpansionList p d).Pairwise (· ≤ ·) :=
  flatMap_replicate_zipIdx_pairwise hp (Nat.digits p d) 0

lemma radixExpansionList_mem_pos {p : ℕ} (hp : 1 ≤ p) (d x : ℕ)
    (hx : x ∈ radixExpansionList p d) : 1 ≤ x := by
  simpa using flatMap_replicate_zipIdx_mem_ge hp (Nat.digits p d) 0 hx

/-- Taking the first `k` elements from the expanded list splits each digit `L[i]` into
`min (L[i]) (k - prev_i)` where `prev_i = ∑_{j < i} L[j]`. -/
private lemma take_flatMap_replicate_zipIdx_sum (L : List ℕ) (p s k : ℕ) :
    (((L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).take k).sum =
      ∑ i ∈ Finset.range L.length,
        min (L.getD i 0) (k - ∑ j ∈ Finset.range i, L.getD j 0) * p ^ (s + i) := by
  induction L generalizing s k with
  | nil => simp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.take_append, List.sum_append,
      List.take_replicate, List.sum_replicate, smul_eq_mul, List.length_replicate,
      ih (s + 1) (k - a), List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, Finset.range_zero,
      Finset.sum_empty, Nat.sub_zero, min_comm a k]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprev : ∑ j ∈ Finset.range (i + 1), (a :: t).getD j 0 =
        a + ∑ j ∈ Finset.range i, t.getD j 0 := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hprev, Nat.sub_add_eq, add_assoc, add_comm 1 i]

/-- Dropping the first `k` elements from the expanded list leaves the complementary digit
`L[i] - min (L[i]) (k - prev_i)` at each position `i`. -/
private lemma drop_flatMap_replicate_zipIdx_sum (L : List ℕ) (p s k : ℕ) :
    (((L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).drop k).sum =
      ∑ i ∈ Finset.range L.length,
        (L.getD i 0 - min (L.getD i 0) (k - ∑ j ∈ Finset.range i, L.getD j 0)) * p ^ (s + i) := by
  have htot := flatMap_replicate_zipIdx_sum L p s
  have htake := take_flatMap_replicate_zipIdx_sum L p s k
  have hsplit : (((L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).take k).sum +
      (((L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).drop k).sum =
      ((L.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hsum : (∑ i ∈ Finset.range L.length,
        min (L.getD i 0) (k - ∑ j ∈ Finset.range i, L.getD j 0) * p ^ (s + i)) +
      (∑ i ∈ Finset.range L.length,
        (L.getD i 0 - min (L.getD i 0) (k - ∑ j ∈ Finset.range i, L.getD j 0)) * p ^ (s + i)) =
      ∑ i ∈ Finset.range L.length, L.getD i 0 * p ^ (s + i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, Nat.add_sub_of_le (min_le_left _ _)]
  omega

/-- Auxiliary digit-splitting functions for `r = excessRadixSum p d` and `s = d - r`. -/
private def rDigit (p d i : ℕ) : ℕ :=
  min ((Nat.digits p d).getD i 0)
    ((digitSum p d - (p - 1)) - ∑ j ∈ Finset.range i, (Nat.digits p d).getD j 0)

private def sDigit (p d i : ℕ) : ℕ :=
  (Nat.digits p d).getD i 0 - rDigit p d i

private lemma excessRadixSum_eq_sum_rDigit (p d : ℕ) :
    excessRadixSum p d =
      ∑ i ∈ Finset.range (Nat.digits p d).length, rDigit p d i * p ^ i := by
  unfold excessRadixSum radixExpansionList rDigit
  simpa using take_flatMap_replicate_zipIdx_sum (Nat.digits p d) p 0 (digitSum p d - (p - 1))

lemma excessRadixSum_le (p d : ℕ) : excessRadixSum p d ≤ d := by
  unfold excessRadixSum
  have hsplit : ((radixExpansionList p d).take (digitSum p d - (p - 1))).sum +
      ((radixExpansionList p d).drop (digitSum p d - (p - 1))).sum = d := by
    rw [← List.sum_append, List.take_append_drop, radixExpansionList_sum]
  omega

private lemma sub_excessRadixSum_eq_drop_sum (p d : ℕ) :
    d - excessRadixSum p d =
      ((radixExpansionList p d).drop (digitSum p d - (p - 1))).sum := by
  unfold excessRadixSum
  have hsplit : ((radixExpansionList p d).take (digitSum p d - (p - 1))).sum +
      ((radixExpansionList p d).drop (digitSum p d - (p - 1))).sum = d := by
    rw [← List.sum_append, List.take_append_drop, radixExpansionList_sum]
  omega

private lemma sub_excessRadixSum_eq_sum_sDigit (p d : ℕ) :
    d - excessRadixSum p d =
      ∑ i ∈ Finset.range (Nat.digits p d).length, sDigit p d i * p ^ i := by
  rw [sub_excessRadixSum_eq_drop_sum]
  unfold radixExpansionList sDigit rDigit
  simpa using drop_flatMap_replicate_zipIdx_sum (Nat.digits p d) p 0 (digitSum p d - (p - 1))

private lemma rDigit_add_sDigit (p d i : ℕ) :
    rDigit p d i + sDigit p d i = (Nat.digits p d).getD i 0 := by
  unfold sDigit rDigit
  exact Nat.add_sub_of_le (min_le_left _ _)

private lemma rDigit_lt {p : ℕ} (hp : 2 ≤ p) (d i : ℕ) : rDigit p d i < p :=
  lt_of_le_of_lt (min_le_left _ _) (digits_getD_lt_base hp d i)

private lemma sDigit_lt {p : ℕ} (hp : 2 ≤ p) (d i : ℕ) : sDigit p d i < p :=
  lt_of_le_of_lt (Nat.sub_le _ _) (digits_getD_lt_base hp d i)

private lemma excessRadixSum_div_pow_mod {p : ℕ} (hp : 2 ≤ p) (d i : ℕ) :
    excessRadixSum p d / p ^ i % p =
      if i < (Nat.digits p d).length then rDigit p d i else 0 := by
  rw [excessRadixSum_eq_sum_rDigit]
  exact sum_digits_div_pow_mod hp (rDigit p d) (fun m _ => rDigit_lt hp d m) i

private lemma sub_excessRadixSum_div_pow_mod {p : ℕ} (hp : 2 ≤ p) (d i : ℕ) :
    (d - excessRadixSum p d) / p ^ i % p =
      if i < (Nat.digits p d).length then sDigit p d i else 0 := by
  rw [sub_excessRadixSum_eq_sum_sDigit]
  exact sum_digits_div_pow_mod hp (sDigit p d) (fun m _ => sDigit_lt hp d m) i

/-- Carry-free base-`p` addition: `excessRadixSum p d + (d - excessRadixSum p d) = d` without
any base-`p` carries. -/
lemma excessRadixSum_carryFree {p : ℕ} (hp : 2 ≤ p) (d i : ℕ) :
    excessRadixSum p d / p ^ i % p + (d - excessRadixSum p d) / p ^ i % p =
      d / p ^ i % p := by
  rw [excessRadixSum_div_pow_mod hp, sub_excessRadixSum_div_pow_mod hp,
    ← digits_getD_eq_div_mod hp]
  split_ifs with hi
  · exact rDigit_add_sDigit p d i
  · push Not at hi
    rw [zero_add, digits_getD_eq_div_mod hp, div_pow_eq_zero_of_digits_length_le hp d i hi]
    simp

/-- Consequently `p` never divides `d.choose (excessRadixSum p d)`. -/
lemma not_dvd_choose_excessRadixSum {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    ¬ p ∣ d.choose (excessRadixSum p d) := by
  rw [not_dvd_choose_iff_digits_le]
  intro i
  have h := excessRadixSum_carryFree hp.out.two_le d i
  omega

/-- General base-`b` digit sum of a valid base-`b` digit expansion `∑_{i < L} f i * b ^ i`. -/
private lemma digitSum_of_sum_digits {b : ℕ} (hb : 2 ≤ b) {L : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i < L, f i < b) :
    digitSum b (∑ i ∈ Finset.range L, f i * b ^ i) = ∑ i ∈ Finset.range L, f i := by
  induction L generalizing f with
  | zero => simp [digitSum]
  | succ L ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hmul : ∑ x ∈ Finset.range L, f (x + 1) * b ^ (x + 1) =
        b * ∑ x ∈ Finset.range L, f (x + 1) * b ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
    rw [hmul, pow_zero, mul_one]
    let N := b * (∑ x ∈ Finset.range L, f (x + 1) * b ^ x) + f 0
    have hf0 : f 0 < b := hf 0 (Nat.zero_lt_succ L)
    have hmod : N % b = f 0 := by
      dsimp [N]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hf0]
    have hdiv : N / b = ∑ x ∈ Finset.range L, f (x + 1) * b ^ x := by
      dsimp [N]
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf0, add_zero]
    have hsub := digitSum_sub_mod_eq_digitSum_div hb N
    have hmod_le : N % b ≤ digitSum b N := by
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · simp [hN0, digitSum]
      · unfold digitSum
        rw [Nat.digits_def' (by omega) hNpos, List.sum_cons]
        omega
    have hrec := ih (fun x => f (x + 1)) (fun x hx => hf (x + 1) (Nat.succ_lt_succ hx))
    change digitSum b N = (∑ x ∈ Finset.range L, f (x + 1)) + f 0
    rw [hdiv, hmod] at hsub
    rw [hmod] at hmod_le
    omega

private lemma sum_min_prefix_sub (L : List ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range L.length,
      min (L.getD i 0) (k - ∑ j ∈ Finset.range i, L.getD j 0) = min L.sum k := by
  induction L generalizing k with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.range_zero, Finset.sum_empty,
      Nat.sub_zero]
    have htail : ∑ i ∈ Finset.range t.length,
        min (t.getD i 0) (k - ∑ j ∈ Finset.range (i + 1), (a :: t).getD j 0) =
        min t.sum (k - a) := by
      rw [← ih (k - a)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprev : ∑ j ∈ Finset.range (i + 1), (a :: t).getD j 0 =
          a + ∑ j ∈ Finset.range i, t.getD j 0 := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      rw [hprev, Nat.sub_add_eq]
    rw [htail]
    omega

lemma digitSum_excessRadixSum {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    digitSum p (excessRadixSum p d) = digitSum p d - (p - 1) := by
  rw [excessRadixSum_eq_sum_rDigit, digitSum_of_sum_digits hp (rDigit p d) (fun i _ => rDigit_lt hp d i)]
  unfold rDigit
  rw [sum_min_prefix_sub]
  have hsum : (Nat.digits p d).sum = digitSum p d := rfl
  rw [hsum]
  omega

lemma digitSum_sub_excessRadixSum {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    digitSum p (d - excessRadixSum p d) = min (p - 1) (digitSum p d) := by
  rw [sub_excessRadixSum_eq_sum_sDigit,
    digitSum_of_sum_digits hp (sDigit p d) (fun i _ => sDigit_lt hp d i)]
  have hadd : (∑ i ∈ Finset.range (Nat.digits p d).length, rDigit p d i) +
      (∑ i ∈ Finset.range (Nat.digits p d).length, sDigit p d i) = digitSum p d := by
    rw [← Finset.sum_add_distrib, digitSum_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => rDigit_add_sDigit p d i
  have hr : ∑ i ∈ Finset.range (Nat.digits p d).length, rDigit p d i = digitSum p d - (p - 1) := by
    rw [← digitSum_of_sum_digits hp (rDigit p d) (fun i _ => rDigit_lt hp d i),
      ← excessRadixSum_eq_sum_rDigit, digitSum_excessRadixSum hp]
  omega

lemma excessRadixSum_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    excessRadixSum p d = 0 ↔ digitSum p d ≤ p - 1 := by
  constructor
  · intro h0
    have hs := digitSum_excessRadixSum hp d
    rw [h0] at hs
    simp [digitSum] at hs
    unfold digitSum
    omega
  · intro hle
    unfold excessRadixSum
    have : digitSum p d - (p - 1) = 0 := by omega
    simp [this]

lemma excessRadixSum_pos_iff {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    0 < excessRadixSum p d ↔ p ≤ digitSum p d := by
  have h := excessRadixSum_eq_zero_iff hp d
  omega

/-- Legendre's formula identity: `shiftPrecisionExp p d = v_p((p * r)!)`. -/
lemma shiftPrecisionExp_eq_padicValNat_factorial {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    shiftPrecisionExp p d = padicValNat p (Nat.factorial (p * excessRadixSum p d)) := by
  unfold shiftPrecisionExp
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  set r := excessRadixSum p d
  have hp2 : 2 ≤ p := hp.out.two_le
  set b := Nat.log p (p * r) + 2
  have hb1 : Nat.log p (p * r) < b := by omega
  have hb2 : Nat.log p r < b - 1 := by
    have hle : Nat.log p r ≤ Nat.log p (p * r) := Nat.log_mono_right (Nat.le_mul_of_pos_left r hp.out.pos)
    omega
  rw [multiplicity_factorial hb1, multiplicity_factorial hb2]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one, Nat.mul_div_cancel_left r hp.out.pos]
  congr 1
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ⟨j - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro i _
    rw [pow_succ', Nat.mul_div_mul_left _ _ hp.out.pos]

/-- Exact recovery of the `ZMod p` existence condition (`DISC-0029`):
`shiftPrecisionExp p d = 0 ↔ digitSum p d ≤ p - 1`. -/
theorem shiftPrecisionExp_eq_zero_iff {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    shiftPrecisionExp p d = 0 ↔ digitSum p d ≤ p - 1 := by
  unfold shiftPrecisionExp
  constructor
  · intro h
    have hr0 : excessRadixSum p d = 0 := by omega
    exact (excessRadixSum_eq_zero_iff hp.out.two_le d).1 hr0
  · intro hle
    have hr0 : excessRadixSum p d = 0 := (excessRadixSum_eq_zero_iff hp.out.two_le d).2 hle
    rw [hr0, Nat.factorial_zero, Nat.padicValNat_def]
    simp

/-- Exact recovery of the `ZMod (p ^ 2)` Tier 0/1 vs Tier 2 threshold (`DISC-0029`):
`shiftPrecisionExp p d ≤ 1 ↔ digitSum p d ≤ p ∧ digitSum p d - d % p ≤ p - 1`. -/
theorem shiftPrecisionExp_le_one_iff {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    shiftPrecisionExp p d ≤ 1 ↔ digitSum p d ≤ p ∧ digitSum p d - d % p ≤ p - 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hr_iff : shiftPrecisionExp p d ≤ 1 ↔ excessRadixSum p d ≤ 1 := by
    unfold shiftPrecisionExp
    constructor
    · intro h; omega
    · intro h
      interval_cases hr : excessRadixSum p d
      · simp [Nat.padicValNat_def]
      · simp [Nat.padicValNat_def]
  rw [hr_iff]
  constructor
  · intro hr1
    have hds_r : digitSum p (excessRadixSum p d) ≤ excessRadixSum p d := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr1 with h0 | h1
      · simp [h0, digitSum]
      · rw [h1]
        have : Nat.digits p 1 = [1] := Nat.digits_of_lt p 1 (by omega) (by omega)
        simp [digitSum, this]
    rw [digitSum_excessRadixSum hp2] at hds_r
    have hds_le : digitSum p d ≤ p := by omega
    refine ⟨hds_le, ?_⟩
    by_cases hle : digitSum p d ≤ p - 1
    · omega
    · have hds_eq : digitSum p d = p := by omega
      have hr_eq : excessRadixSum p d = 1 := by
        have hpos := (excessRadixSum_pos_iff hp2 d).2 (by omega)
        omega
      have hmod_r : excessRadixSum p d % p = 1 := by
        rw [hr_eq, Nat.mod_eq_of_lt (by omega)]
      have hcf := excessRadixSum_carryFree hp2 d 0
      simp only [pow_zero, Nat.div_one] at hcf
      omega
  · rintro ⟨hds_le, hhigh_le⟩
    by_cases hle : digitSum p d ≤ p - 1
    · rw [(excessRadixSum_eq_zero_iff hp2 d).2 hle]; omega
    · have hds_eq : digitSum p d = p := by omega
      have hmod_pos : 1 ≤ d % p := by omega
      have hd_pos : 0 < d := by
        by_contra h0
        simp at h0
        simp [h0, digitSum] at hds_eq
        omega
      have hlen_pos : 0 < (Nat.digits p d).length := by
        rw [Nat.digits_def' (by omega) hd_pos]; simp
      have hd0 : (Nat.digits p d).getD 0 0 = d % p := by
        simpa using digits_getD_eq_div_mod hp2 d 0
      rw [excessRadixSum_eq_sum_rDigit]
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, rDigit, Finset.range_zero, Finset.sum_empty, Nat.sub_zero,
          hd0, hds_eq]
        have : p - (p - 1) = 1 := by omega
        rw [this]
        omega
      · intro i hi hi0
        have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have hprev : d % p ≤ ∑ j ∈ Finset.range i, (Nat.digits p d).getD j 0 := by
          rw [← hd0]
          exact Finset.single_le_sum (f := fun j => (Nat.digits p d).getD j 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi_pos)
        have hzero : rDigit p d i = 0 := by
          unfold rDigit
          rw [hds_eq]
          have hsub0 : p - (p - 1) - ∑ j ∈ Finset.range i, (Nat.digits p d).getD j 0 = 0 := by omega
          rw [hsub0, min_eq_right (Nat.zero_le _)]
        simp [hzero]
      · intro h0; exact absurd (Finset.mem_range.2 hlen_pos) h0

/-- Cutoff structure when `excessRadixSum p d > 0`: let `e` be the smallest base-`p` digit
position of `s = d - r` with nonzero digit, and `P = p ^ e`, `H = s / P`. Then:
1. `P ∣ s`
2. `digitSum p H = p - 1`
3. `r / P + H % p ≤ p - 1`
4. `p * r + (p - 1) ≤ d` (in particular `p * r < d`). -/
lemma excessRadixSum_cutoff_structure {p : ℕ} (hp : 2 ≤ p) {d : ℕ}
    (hr : 0 < excessRadixSum p d) :
    ∃ e : ℕ,
      let r := excessRadixSum p d
      let s := d - r
      let P := p ^ e
      let H := s / P
      P ∣ s ∧ digitSum p H = p - 1 ∧ r / P + H % p ≤ p - 1 ∧ p * r + (p - 1) ≤ d := by
  set r := excessRadixSum p d
  set s := d - r
  set L := (Nat.digits p d).length
  have hds_d : p ≤ digitSum p d := (excessRadixSum_pos_iff hp d).1 hr
  have hds_s : digitSum p s = p - 1 := by
    have h1 : digitSum p s = min (p - 1) (digitSum p d) := digitSum_sub_excessRadixSum hp d
    omega
  have hs_sum : ∑ i ∈ Finset.range L, sDigit p d i = p - 1 := by
    have h1 := digitSum_of_sum_digits hp (L := L) (sDigit p d) (fun i _ => sDigit_lt hp d i)
    rw [← sub_excessRadixSum_eq_sum_sDigit] at h1
    exact h1.symm.trans hds_s
  have hex_s : ∃ i, i < L ∧ 0 < sDigit p d i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ Finset.range L, sDigit p d i = 0 :=
      Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hall i (Finset.mem_range.1 hi))
    omega
  let e := Nat.find hex_s
  have he_spec : e < L ∧ 0 < sDigit p d e := Nat.find_spec hex_s
  have he_min : ∀ i < e, sDigit p d i = 0 := by
    intro i hi
    have hnot := Nat.find_min hex_s hi
    push Not at hnot
    exact Nat.eq_zero_of_le_zero (hnot (lt_trans hi he_spec.1))
  have hr_gt_zero : ∀ i, e < i → i < L → rDigit p d i = 0 := by
    intro i hei hiL
    have hse : rDigit p d e < (Nat.digits p d).getD e 0 := by
      have := rDigit_add_sDigit p d e
      omega
    have hk_lt : (digitSum p d - (p - 1)) - ∑ j ∈ Finset.range e, (Nat.digits p d).getD j 0 <
        (Nat.digits p d).getD e 0 := by
      unfold rDigit at hse
      omega
    have hprev_ge : ∑ j ∈ Finset.range (e + 1), (Nat.digits p d).getD j 0 ≤
        ∑ j ∈ Finset.range i, (Nat.digits p d).getD j 0 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hei)
    rw [Finset.sum_range_succ] at hprev_ge
    unfold rDigit
    have hsub0 : (digitSum p d - (p - 1)) - ∑ j ∈ Finset.range i, (Nat.digits p d).getD j 0 = 0 := by
      omega
    rw [hsub0, min_eq_right (Nat.zero_le _)]
  set P := p ^ e
  have hP_pos : 0 < P := Nat.pow_pos (by omega)
  -- Express `s` as `P * H_val`
  have hs_eq_mul : s = P * ∑ j ∈ Finset.range (L - e), sDigit p d (e + j) * p ^ j := by
    have hs_sum_d := sub_excessRadixSum_eq_sum_sDigit p d
    change s = ∑ i ∈ Finset.range L, sDigit p d i * p ^ i at hs_sum_d
    rw [hs_sum_d]
    have hsplit : L = e + (L - e) := (Nat.add_sub_of_le (le_of_lt he_spec.1)).symm
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_add]
    have hlow0 : ∑ i ∈ Finset.range e, sDigit p d i * p ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [he_min i (Finset.mem_range.1 hi), zero_mul]
    rw [hlow0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have hP_dvd_s : P ∣ s := ⟨_, hs_eq_mul⟩
  have hH_eq : s / P = ∑ j ∈ Finset.range (L - e), sDigit p d (e + j) * p ^ j := by
    rw [hs_eq_mul, Nat.mul_div_cancel_left _ hP_pos]
  have hds_H : digitSum p (s / P) = p - 1 := by
    rw [hH_eq, digitSum_of_sum_digits hp (fun j => sDigit p d (e + j)) (fun j _ => sDigit_lt hp d _)]
    have hsplit : L = e + (L - e) := (Nat.add_sub_of_le (le_of_lt he_spec.1)).symm
    have hsum_split : ∑ i ∈ Finset.range L, sDigit p d i =
        (∑ i ∈ Finset.range e, sDigit p d i) + ∑ j ∈ Finset.range (L - e), sDigit p d (e + j) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_range_add _ e (L - e)
    have hlow0 : ∑ i ∈ Finset.range e, sDigit p d i = 0 :=
      Finset.sum_eq_zero fun i hi => he_min i (Finset.mem_range.1 hi)
    omega
  have hH_mod : (s / P) % p = sDigit p d e := by
    have h1 := sum_digits_div_pow_mod hp (L := L - e) (fun j => sDigit p d (e + j))
      (fun j _ => sDigit_lt hp d _) 0
    rw [← hH_eq, pow_zero, Nat.div_one] at h1
    have hpos : 0 < L - e := by omega
    simpa [hpos] using h1
  -- Express `r = r_low + rDigit p d e * P` with `r_low < P`
  set r_low := ∑ i ∈ Finset.range e, rDigit p d i * p ^ i
  have hr_eq_split : r = r_low + rDigit p d e * P := by
    have hr_sum_d := excessRadixSum_eq_sum_rDigit p d
    change r = ∑ i ∈ Finset.range L, rDigit p d i * p ^ i at hr_sum_d
    rw [hr_sum_d]
    have hsplit : L = (e + 1) + (L - (e + 1)) := by omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have hhigh0 : ∑ j ∈ Finset.range (L - (e + 1)), rDigit p d (e + 1 + j) * p ^ (e + 1 + j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_range] at hj
        rw [hr_gt_zero (e + 1 + j) (by omega) (by omega), zero_mul]
    rw [hhigh0, add_zero]
  have hr_low_lt : r_low < P := by
    have hbound : ∀ k : ℕ, (∑ i ∈ Finset.range k, rDigit p d i * p ^ i) < p ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hlt : rDigit p d k ≤ p - 1 := by
          have := rDigit_lt hp d k; omega
        have hmul : rDigit p d k * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ hlt
        have hp_sub : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
          have : (p - 1 + 1) * p ^ k = p * p ^ k := by rw [Nat.sub_add_cancel (by omega)]
          linarith
        omega
    exact hbound e
  have hr_div_P : r / P = rDigit p d e := by
    rw [hr_eq_split, add_comm, mul_comm, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hr_low_lt, add_zero]
  have hr_add_H : r / P + (s / P) % p ≤ p - 1 := by
    rw [hr_div_P, hH_mod, rDigit_add_sDigit]
    have := digits_getD_lt_base hp d e
    omega
  -- Prove `p * r + (p - 1) ≤ d`, equivalently `(p - 1) * r + (p - 1) ≤ s`
  have hs_ge : sDigit p d e * P + (p - 1 - sDigit p d e) * (p * P) ≤ s := by
    rw [hs_eq_mul]
    have hL_pos : 0 < L - e := by omega
    have hL_split : L - e = 1 + (L - e - 1) := by omega
    have hsum_split : ∑ j ∈ Finset.range (L - e), sDigit p d (e + j) * p ^ j =
        sDigit p d e + ∑ j ∈ Finset.range (L - e - 1), sDigit p d (e + (j + 1)) * p ^ (j + 1) := by
      conv_lhs => rw [hL_split]
      rw [Finset.sum_range_add]
      simp [add_comm]
    have htail_ge : (∑ j ∈ Finset.range (L - e - 1), sDigit p d (e + (j + 1))) * p ≤
        ∑ j ∈ Finset.range (L - e - 1), sDigit p d (e + (j + 1)) * p ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      exact Nat.mul_le_mul_left _ (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega))
    have htail_sum : ∑ j ∈ Finset.range (L - e - 1), sDigit p d (e + (j + 1)) =
        p - 1 - sDigit p d e := by
      have htot : ∑ j ∈ Finset.range (L - e), sDigit p d (e + j) = p - 1 := by
        rw [← digitSum_of_sum_digits hp (fun j => sDigit p d (e + j)) (fun j _ => sDigit_lt hp d _),
          ← hH_eq, hds_H]
      conv_lhs at htot => rw [hL_split]
      rw [Finset.sum_range_add] at htot
      simp only [Finset.range_one, Finset.sum_singleton, add_zero] at htot
      have hrew : ∑ j ∈ Finset.range (L - e - 1), sDigit p d (e + (1 + j)) =
          ∑ j ∈ Finset.range (L - e - 1), sDigit p d (e + (j + 1)) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      rw [hrew] at htot
      omega
    rw [hsum_split, mul_add]
    have h1 : (p - 1 - sDigit p d e) * (p * P) = P * ((p - 1 - sDigit p d e) * p) := by ring
    rw [h1, ← htail_sum]
    have h2 := Nat.mul_le_mul_left P htail_ge
    linarith
  have hpr_le : p * r + (p - 1) ≤ d := by
    have hre_le : rDigit p d e ≤ p - 1 - sDigit p d e := by omega
    have h1 : (p - 1) * r + (p - 1) = (p - 1) * rDigit p d e * P + (p - 1) * (r_low + 1) := by
      rw [hr_eq_split]; ring
    have h2 : (p - 1) * rDigit p d e * P ≤ (p - 1) * (p - 1 - sDigit p d e) * P :=
      Nat.mul_le_mul_right P (Nat.mul_le_mul_left (p - 1) hre_le)
    have h3 : (p - 1) * (r_low + 1) ≤ (p - 1) * P := Nat.mul_le_mul_left (p - 1) hr_low_lt
    have hp1 : 1 ≤ p := by omega
    have h4 : (p - 1) * (p - 1 - sDigit p d e) * P + (p - 1) * P =
        sDigit p d e * P + (p - 1 - sDigit p d e) * (p * P) := by
      have hse_le : sDigit p d e ≤ p - 1 := by
        have := sDigit_lt hp d e; omega
      zify [hp1, hse_le]
      ring
    have hd_eq : r + s = d := Nat.add_sub_of_le (excessRadixSum_le p d)
    have hpr_eq : p * r = r + (p - 1) * r := by
      zify [hp1]; ring
    omega
  exact ⟨e, hP_dvd_s, hds_H, hr_add_H, hpr_le⟩

lemma mul_excessRadixSum_add_le {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (hr : 0 < excessRadixSum p d) :
    p * excessRadixSum p d + (p - 1) ≤ d := by
  obtain ⟨_, _, _, _, h⟩ := excessRadixSum_cutoff_structure hp hr
  exact h

lemma mul_excessRadixSum_lt {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (hr : 0 < excessRadixSum p d) :
    p * excessRadixSum p d < d := by
  have h := mul_excessRadixSum_add_le hp hr
  omega

/-- For `p = 2` and `d ≥ 1`, deleting the single largest binary place value leaves
`excessRadixSum 2 d = d - 2 ^ Nat.log 2 d < 2 ^ Nat.log 2 d`. -/
lemma excessRadixSum_two_eq {d : ℕ} (hd : 1 ≤ d) :
    d = 2 ^ Nat.log 2 d + excessRadixSum 2 d ∧ excessRadixSum 2 d < 2 ^ Nat.log 2 d := by
  have hlen : (Nat.digits 2 d).length = Nat.log 2 d + 1 := by
    have hlt : d < 2 ^ (Nat.digits 2 d).length := Nat.lt_base_pow_length_digits (by omega)
    have hpos : 0 < (Nat.digits 2 d).length := by
      rw [Nat.digits_def' (by omega) (by omega)]; simp
    have hge : 2 ^ ((Nat.digits 2 d).length - 1) ≤ d := by
      have h2 := Nat.base_pow_length_digits_le 2 d (by omega) (by omega)
      have hpow : 2 ^ (Nat.digits 2 d).length = 2 * 2 ^ ((Nat.digits 2 d).length - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
    have hlog : Nat.log 2 d = (Nat.digits 2 d).length - 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
      exact ⟨hge, by rwa [Nat.sub_add_cancel hpos]⟩
    omega
  have hpow_le : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hpow_gt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by omega) d
  have hlast_digit : (Nat.digits 2 d).getD (Nat.log 2 d) 0 = 1 := by
    rw [digits_getD_eq_div_mod (by omega)]
    have hdiv : d / 2 ^ Nat.log 2 d = 1 := by
      have h1 : 1 ≤ d / 2 ^ Nat.log 2 d := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (by omega)
      have h2 : d / 2 ^ Nat.log 2 d < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
        rw [pow_succ'] at hpow_gt
        omega
      omega
    rw [hdiv]
  have hds_pos : 1 ≤ digitSum 2 d := by
    rw [digitSum_eq_sum_range]
    have hmem : Nat.log 2 d ∈ Finset.range (Nat.digits 2 d).length := by
      rw [Finset.mem_range, hlen]; omega
    calc 1 = (Nat.digits 2 d).getD (Nat.log 2 d) 0 := hlast_digit.symm
      _ ≤ ∑ m ∈ Finset.range (Nat.digits 2 d).length, (Nat.digits 2 d).getD m 0 :=
        Finset.single_le_sum (f := fun m => (Nat.digits 2 d).getD m 0)
          (fun _ _ => Nat.zero_le _) hmem
  -- Compute `sDigit 2 d i`: `0` for `i < Nat.log 2 d`, `1` at `i = Nat.log 2 d`.
  have hs_eq : d - excessRadixSum 2 d = 2 ^ Nat.log 2 d := by
    rw [sub_excessRadixSum_eq_sum_sDigit, hlen, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range (Nat.log 2 d), sDigit 2 d i * 2 ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hprev_lt : ∑ j ∈ Finset.range (i + 1), (Nat.digits 2 d).getD j 0 ≤ digitSum 2 d - 1 := by
        have htot : digitSum 2 d =
            (∑ j ∈ Finset.range (Nat.log 2 d), (Nat.digits 2 d).getD j 0) + 1 := by
          rw [digitSum_eq_sum_range, hlen, Finset.sum_range_succ, hlast_digit]
        have hsub : ∑ j ∈ Finset.range (i + 1), (Nat.digits 2 d).getD j 0 ≤
            ∑ j ∈ Finset.range (Nat.log 2 d), (Nat.digits 2 d).getD j 0 :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hi)
        omega
      rw [Finset.sum_range_succ] at hprev_lt
      have hs0 : sDigit 2 d i = 0 := by
        unfold sDigit rDigit
        have : min ((Nat.digits 2 d).getD i 0)
            (digitSum 2 d - (2 - 1) - ∑ j ∈ Finset.range i, (Nat.digits 2 d).getD j 0) =
            (Nat.digits 2 d).getD i 0 := min_eq_left (by omega)
        rw [this, Nat.sub_self]
      simp [hs0]
    have htop : sDigit 2 d (Nat.log 2 d) = 1 := by
      have htot : digitSum 2 d =
          (∑ j ∈ Finset.range (Nat.log 2 d), (Nat.digits 2 d).getD j 0) + 1 := by
        rw [digitSum_eq_sum_range, hlen, Finset.sum_range_succ, hlast_digit]
      unfold sDigit rDigit
      rw [hlast_digit]
      have hsub0 : digitSum 2 d - (2 - 1) - ∑ j ∈ Finset.range (Nat.log 2 d), (Nat.digits 2 d).getD j 0 = 0 := by
        omega
      rw [hsub0, min_eq_right (Nat.zero_le _), Nat.sub_zero]
    rw [hlow, zero_add, htop, one_mul]
  have hle := excessRadixSum_le 2 d
  rw [pow_succ'] at hpow_gt
  constructor <;> omega

/-! ## Section 2: Finite-Ring Duality & Universal Shift Witness at `m ≥ E_p(d) + 1` -/

/-- General commutative-ring duality obstruction (formalized in Lean by Codex in
`Exploration/CodexShiftPrecisionDual.lean` as part of Codex's broader `CAND-0242` discovery and
paper proof in `experiments/codex-shift-precision/RESULT.md`): any pointwise relation between
`coeff * a ^ d` and a binomially weighted combination of lower powers on the support `A` forces
`coeff * γ = 0`. -/
theorem relation_annihilates_target {R : Type*} [CommRing R]
    {d : ℕ} {γ coeff : R} {A : Finset R} {c : R → R} (b : ℕ → R)
    (h : IsShiftAnnihilator d γ A c)
    (hrel : ∀ a ∈ A, coeff * a ^ d =
      ∑ k ∈ Finset.range d, b k * (d.choose k : R) * a ^ k) :
    coeff * γ = 0 := by
  calc
    coeff * γ = ∑ a ∈ A, c a * (coeff * a ^ d) := by
      rw [← h.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ A, ∑ k ∈ Finset.range d, (b k * (d.choose k : R)) * (c a * a ^ k) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hrel a ha, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.range d, b k * ((d.choose k : R) * ∑ a ∈ A, c a * a ^ k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun k hk => by rw [h.1 k (Finset.mem_range.mp hk), mul_zero]

/-- If a monic binomially constrained integer polynomial is identically divisible by `p ^ m` on `ℤ`,
then every degree-`d` shift-annihilator over `ZMod (p ^ m)` has target `γ = 0`. -/
lemma shiftAnnihilator_target_eq_zero_of_dvd_binomPoly {p d m : ℕ} [hp : Fact p.Prime]
    {c : ℕ → ℤ} (hc : c d = 1)
    (hdvd : ∀ x : ℤ, (p : ℤ) ^ m ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k)
    {γ : ZMod (p ^ m)} {A : Finset (ZMod (p ^ m))} {w : ZMod (p ^ m) → ZMod (p ^ m)}
    (h : IsShiftAnnihilator d γ A w) :
    γ = 0 := by
  have hrel : ∀ a ∈ A, (1 : ZMod (p ^ m)) * a ^ d =
      ∑ k ∈ Finset.range d, (-(c k : ZMod (p ^ m))) * (d.choose k : ZMod (p ^ m)) * a ^ k := by
    intro a _
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    have hdiv := hdvd (a.val : ℤ)
    have hcast : ((∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * (a.val : ℤ) ^ k : ℤ) :
        ZMod (p ^ m)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hdiv
    rw [Finset.sum_range_succ, Nat.choose_self, hc] at hcast
    push_cast at hcast
    have ha : ((a.val : ℕ) : ZMod (p ^ m)) = a := ZMod.natCast_zmod_val a
    simp only [ha, one_mul] at hcast
    rw [one_mul]
    have hsum : ∑ k ∈ Finset.range d, (-(c k : ZMod (p ^ m))) * (d.choose k : ZMod (p ^ m)) * a ^ k =
        -(∑ k ∈ Finset.range d, (d.choose k : ZMod (p ^ m)) * (c k : ZMod (p ^ m)) * a ^ k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    exact eq_neg_of_add_eq_zero_right hcast
  have h0 := relation_annihilates_target (fun k => -(c k : ZMod (p ^ m))) h hrel
  simpa using h0

/-- The `r`-th forward difference of `x ^ l` at `0` (equals `r! * S(l, r)`):
`fwdDiffPow l r = ∑ j ≤ r, (-1)^(r - j) * r.choose j * j^l`. -/
def fwdDiffPow (l r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * (j : ℤ) ^ l

/-- Shifting the argument of `fwdDiffPow` by `+1`:
`∑ j ≤ r, (-1)^(r - j) * r.choose j * (j + 1)^l = fwdDiffPow l (r + 1) + fwdDiffPow l r`. -/
lemma fwdDiffPow_shift_eq (l r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * ((j : ℤ) + 1) ^ l =
      fwdDiffPow l (r + 1) + fwdDiffPow l r := by
  unfold fwdDiffPow
  conv_rhs =>
    arg 1
    rw [Finset.sum_range_succ']
  conv_rhs =>
    arg 2
    rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero]
  have h0 : (-1 : ℤ) ^ (r + 1) * (0 : ℤ) ^ l + (-1 : ℤ) ^ r * (0 : ℤ) ^ l = 0 := by
    rw [pow_succ]; ring
  have hmid : (∑ k ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ (r + 1 - (k + 1)) * ((r + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) ^ l) +
      (∑ k ∈ Finset.range r,
      (-1 : ℤ) ^ (r - (k + 1)) * (r.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) ^ l) =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) * ((k : ℤ) + 1) ^ l := by
    rw [Finset.sum_range_succ _ r, Finset.sum_range_succ _ r]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.cast_add]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hsub : r - k = (r - (k + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ]
    ring
  linarith [h0, hmid]

/-- Stirling recurrence for `fwdDiffPow`:
`fwdDiffPow (l + 1) (r + 1) = (r + 1) * (fwdDiffPow l (r + 1) + fwdDiffPow l r)`. -/
lemma fwdDiffPow_succ_succ (l r : ℕ) :
    fwdDiffPow (l + 1) (r + 1) = (r + 1 : ℤ) * (fwdDiffPow l (r + 1) + fwdDiffPow l r) := by
  rw [← fwdDiffPow_shift_eq l r]
  unfold fwdDiffPow
  rw [Finset.sum_range_succ' _ (r + 1), Finset.mul_sum]
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero l), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have habs : (r + 1).choose (j + 1) * (j + 1) = (r + 1) * r.choose j := by
    by_cases hj : j ≤ r
    · have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hj)
      have h2 := Nat.choose_mul_factorial_mul_factorial hj
      rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ (r), Nat.factorial_succ j] at h1
      have hne : j.factorial * (r - j).factorial ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
      calc (r + 1).choose (j + 1) * (j + 1) * (j.factorial * (r - j).factorial)
          = (r + 1).choose (j + 1) * ((j + 1) * j.factorial) * (r - j).factorial := by ring
        _ = (r + 1) * r.factorial := h1
        _ = (r + 1) * (r.choose j * j.factorial * (r - j).factorial) := by rw [h2]
        _ = (r + 1) * r.choose j * (j.factorial * (r - j).factorial) := by ring
    · push Not at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have habsZ : ((r + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) = (r + 1 : ℤ) * (r.choose j : ℤ) := by
    exact_mod_cast habs
  simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one]
  rw [pow_succ']
  calc (-1 : ℤ) ^ (r - j) * ((r + 1).choose (j + 1) : ℤ) * (((j : ℤ) + 1) * ((j : ℤ) + 1) ^ l)
      = (-1 : ℤ) ^ (r - j) * (((r + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1)) * ((j : ℤ) + 1) ^ l := by
        ring
    _ = (-1 : ℤ) ^ (r - j) * ((r + 1 : ℤ) * (r.choose j : ℤ)) * ((j : ℤ) + 1) ^ l := by
        rw [habsZ]
    _ = (r + 1 : ℤ) * ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * ((j : ℤ) + 1) ^ l) := by ring

lemma fwdDiffPow_zero_succ (r : ℕ) : fwdDiffPow 0 (r + 1) = 0 := by
  unfold fwdDiffPow
  have h := add_pow (1 : ℤ) (-1 : ℤ) (r + 1)
  simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero r), one_pow, one_mul] at h
  simp only [pow_zero, mul_one]
  exact h.symm

lemma fwdDiffPow_eq_zero_of_lt {l r : ℕ} (h : l < r) : fwdDiffPow l r = 0 := by
  induction l generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => exact fwdDiffPow_zero_succ r
  | succ l ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [fwdDiffPow_succ_succ, ih (by omega), ih (by omega)]
      ring

lemma fwdDiffPow_self (r : ℕ) : fwdDiffPow r r = (r.factorial : ℤ) := by
  induction r with
  | zero => simp [fwdDiffPow]
  | succ r ih =>
    rw [fwdDiffPow_succ_succ, fwdDiffPow_eq_zero_of_lt (Nat.lt_succ_self r), zero_add, ih,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

lemma factorial_dvd_fwdDiffPow (l r : ℕ) : (r.factorial : ℤ) ∣ fwdDiffPow l r := by
  induction l generalizing r with
  | zero =>
    cases r with
    | zero => simp [fwdDiffPow]
    | succ r =>
      rw [fwdDiffPow_zero_succ]
      exact dvd_zero _
  | succ l ih =>
    cases r with
    | zero => simp [fwdDiffPow]
    | succ r =>
      rw [fwdDiffPow_succ_succ, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      refine mul_dvd_mul_left (r + 1 : ℤ) ?_
      have h1 : (r.factorial : ℤ) ∣ fwdDiffPow l (r + 1) :=
        dvd_trans (by
          rw [Nat.factorial_succ, Nat.cast_mul]
          exact dvd_mul_left _ _) (ih (r + 1))
      exact dvd_add h1 (ih r)

/-- Exact finite-field power sum `∑ a : ZMod p, a ^ N` (with `0 ^ 0 = 1`). -/
lemma zmod_sum_pow_eq {p : ℕ} [hp : Fact p.Prime] (N : ℕ) :
    ∑ a : ZMod p, a ^ N = if 0 < N ∧ (p - 1) ∣ N then (-1 : ZMod p) else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hN0 : N = 0
  · subst hN0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      ZMod.natCast_self, lt_self_iff_false, false_and, ↓reduceIte]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hsum_units : ∑ a : ZMod p, a ^ N = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ N := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hN0, zero_add]
      refine Finset.sum_bij (fun a ha => Units.mk0 a (Finset.ne_of_mem_erase ha)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ h
        exact congr_arg Units.val h
      · intro u _
        exact ⟨u.val, Finset.mem_erase.2 ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
      · intro _ _; rfl
    rw [hsum_units]
    by_cases hdvd : (p - 1) ∣ N
    · simp only [hNpos, hdvd, and_self, ↓reduceIte]
      rcases hdvd with ⟨q, rfl⟩
      have hone : ∀ u : (ZMod p)ˣ, (u : ZMod p) ^ ((p - 1) * q) = 1 := by
        intro u
        rw [pow_mul]
        have hu : u ^ (p - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one p u
        have hval : (u : ZMod p) ^ (p - 1) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
        rw [hval, one_pow]
      simp only [hone, Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_eq_mul, mul_one]
      have hp1 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        have h : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel (by omega)
        exact_mod_cast (by rw [h]; exact ZMod.natCast_self p : (((p - 1 : ℕ) + 1 : ℕ) : ZMod p) = 0)
      exact eq_neg_of_add_eq_zero_left hp1
    · simp only [hNpos, hdvd, and_false, ↓reduceIte]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      have hgN : g ^ N ≠ 1 := by
        intro h1
        exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
      have hgN_val : (g : ZMod p) ^ N ≠ 1 := by
        intro h1
        apply hgN
        apply Units.ext
        simpa using h1
      have hperm : (g : ZMod p) ^ N * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ N =
          ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ N := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
        simp [mul_pow]
      have hmul0 : ((g : ZMod p) ^ N - 1) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ N = 0 := by
        rw [sub_mul, one_mul, hperm, sub_self]
      exact (mul_eq_zero.1 hmul0).resolve_left (sub_ne_zero.2 hgN_val)

/-- Digit-sum strictly decreases for proper subdigit numbers `u < s`. -/
private lemma digitSum_lt_of_digits_le_of_lt {p : ℕ} (hp : 2 ≤ p) {u s : ℕ}
    (hle : ∀ i, u / p ^ i % p ≤ s / p ^ i % p) (hlt : u < s) :
    digitSum p u < digitSum p s := by
  set L := max (Nat.digits p u).length (Nat.digits p s).length
  have hu_eq : u = ∑ i ∈ Finset.range L, (u / p ^ i % p) * p ^ i := by
    have h1 := eq_sum_digits_pow (b := p) u
    have hsub : (Nat.digits p u).length ≤ L := le_max_left _ _
    have hsplit : L = (Nat.digits p u).length + (L - (Nat.digits p u).length) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ j ∈ Finset.range (L - (Nat.digits p u).length),
        (u / p ^ ((Nat.digits p u).length + j) % p) * p ^ ((Nat.digits p u).length + j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [div_pow_eq_zero_of_digits_length_le hp u _ (by omega)]; simp
    rw [hzero, add_zero]
    conv_lhs => rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [digits_getD_eq_div_mod hp]
  have hs_eq : s = ∑ i ∈ Finset.range L, (s / p ^ i % p) * p ^ i := by
    have h1 := eq_sum_digits_pow (b := p) s
    have hsub : (Nat.digits p s).length ≤ L := le_max_right _ _
    have hsplit : L = (Nat.digits p s).length + (L - (Nat.digits p s).length) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ j ∈ Finset.range (L - (Nat.digits p s).length),
        (s / p ^ ((Nat.digits p s).length + j) % p) * p ^ ((Nat.digits p s).length + j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [div_pow_eq_zero_of_digits_length_le hp s _ (by omega)]; simp
    rw [hzero, add_zero]
    conv_lhs => rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [digits_getD_eq_div_mod hp]
  have hdu : digitSum p u = ∑ i ∈ Finset.range L, u / p ^ i % p := by
    conv_lhs => rw [hu_eq]
    exact digitSum_of_sum_digits hp (fun i => u / p ^ i % p) (fun i _ => Nat.mod_lt _ (by omega))
  have hds : digitSum p s = ∑ i ∈ Finset.range L, s / p ^ i % p := by
    conv_lhs => rw [hs_eq]
    exact digitSum_of_sum_digits hp (fun i => s / p ^ i % p) (fun i _ => Nat.mod_lt _ (by omega))
  have hex : ∃ i ∈ Finset.range L, u / p ^ i % p < s / p ^ i % p := by
    by_contra hall
    push Not at hall
    have heq : u = s := by
      rw [hu_eq, hs_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := hle i
      have h2 := hall i hi
      have : u / p ^ i % p = s / p ^ i % p := by omega
      rw [this]
    omega
  rw [hdu, hds]
  exact Finset.sum_lt_sum (fun i _ => hle i) hex

/-- Universal shift-annihilator witness at every prime-power precision `m ≥ shiftPrecisionExp p d + 1`
(valid for ALL primes `p`, ALL degrees `d : ℕ`, ALL `m ≥ shiftPrecisionExp p d + 1`). -/
theorem exists_nonzero_shiftAnnihilator_of_ge {p d m : ℕ} [hp : Fact p.Prime]
    (hm : shiftPrecisionExp p d + 1 ≤ m) :
    ∃ (γ : ZMod (p ^ m)) (A : Finset (ZMod (p ^ m))) (w : ZMod (p ^ m) → ZMod (p ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator d γ A w := by
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  set r := excessRadixSum p d
  set s := d - r
  set h := digitSum p s
  set E := shiftPrecisionExp p d
  have hr_le_d : r ≤ d := excessRadixSum_le p d
  have hh_le : h ≤ p - 1 := by
    have h1 : h = min (p - 1) (digitSum p d) := digitSum_sub_excessRadixSum hp2 d
    omega
  -- Integer shift grid `A_ℤ = {a + p * j : 0 ≤ a < p, 0 ≤ j ≤ r}`
  let grid : Finset (ℕ × ℕ) := Finset.range p ×ˢ Finset.range (r + 1)
  let shiftZ : ℕ × ℕ → ℤ := fun x => (x.1 : ℤ) + (p : ℤ) * (x.2 : ℤ)
  let wtZ : ℕ × ℕ → ℤ := fun x =>
    (x.1 : ℤ) ^ (p - 1 - h) * (-1 : ℤ) ^ (r - x.2) * (r.choose x.2 : ℤ)
  -- Moment `M k := ∑ x ∈ grid, wtZ x * (shiftZ x) ^ k`
  let M : ℕ → ℤ := fun k => ∑ x ∈ grid, wtZ x * (shiftZ x) ^ k
  -- Exact binomial expansion of `M k`
  have hM_expand : ∀ k : ℕ, M k = ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℤ) * (p : ℤ) ^ l *
        (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - l))) * fwdDiffPow l r := by
    intro k
    dsimp only [M, grid, wtZ, shiftZ]
    rw [Finset.sum_product]
    have hterm : ∀ a ∈ Finset.range p, ∀ j ∈ Finset.range (r + 1),
        (a : ℤ) ^ (p - 1 - h) * (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) *
          ((a : ℤ) + (p : ℤ) * (j : ℤ)) ^ k =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℤ) * (p : ℤ) ^ l * (a : ℤ) ^ (p - 1 - h + (k - l)) *
            ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * (j : ℤ) ^ l) := by
      intro a _ j _
      rw [add_comm (a : ℤ) ((p : ℤ) * (j : ℤ)), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow, pow_add]
      ring
    calc ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range (r + 1),
          (a : ℤ) ^ (p - 1 - h) * (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) *
            ((a : ℤ) + (p : ℤ) * (j : ℤ)) ^ k
        = ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℤ) * (p : ℤ) ^ l * (a : ℤ) ^ (p - 1 - h + (k - l)) *
              ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * (j : ℤ) ^ l) := by
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun j hj => hterm a ha j hj
      _ = ∑ l ∈ Finset.range (k + 1), ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range (r + 1),
            (k.choose l : ℤ) * (p : ℤ) ^ l * (a : ℤ) ^ (p - 1 - h + (k - l)) *
              ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * (j : ℤ) ^ l) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℤ) * (p : ℤ) ^ l *
              (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - l))) * fwdDiffPow l r := by
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold fwdDiffPow
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  -- Divisibility of `p ^ r * r!` by `p ^ E`, and exact `p`-adic valuation `E`
  have hpE_dvd : (p : ℤ) ^ E ∣ (p : ℤ) ^ r * (r.factorial : ℤ) := by
    have hfac_dvd : p ^ padicValNat p r.factorial ∣ r.factorial := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff (multiplicity p r.factorial) r.factorial).2 (Or.inr le_rfl)
    have hnat : p ^ E ∣ p ^ r * r.factorial := by
      change p ^ (r + padicValNat p r.factorial) ∣ p ^ r * r.factorial
      rw [pow_add]
      exact Nat.mul_dvd_mul_left (p ^ r) hfac_dvd
    exact_mod_cast hnat
  have hpE1_not_dvd : ¬ (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ r * (r.factorial : ℤ) := by
    intro hdvd
    have hnat : p ^ (E + 1) ∣ p ^ r * r.factorial := by exact_mod_cast hdvd
    have hne : p ^ r * r.factorial ≠ 0 :=
      mul_ne_zero (pow_ne_zero r hp.out.ne_zero) (Nat.factorial_ne_zero r)
    have hle : E + 1 ≤ multiplicity p (p ^ r * r.factorial) := by
      rcases (multiplicity_dvd_iff (E + 1) (p ^ r * r.factorial)).1 hnat with h0 | hle
      · exact absurd h0 hne
      · exact hle
    rw [Nat.multiplicity_mul (pow_ne_zero r hp.out.ne_zero) (Nat.factorial_ne_zero r),
      Nat.multiplicity_prime_pow r] at hle
    have hEdef : E = r + multiplicity p r.factorial := by
      unfold E shiftPrecisionExp
      rw [Nat.padicValNat_def]
    omega
  -- Every term `l > r` in `M k` is divisible by `p ^ (E + 1)`
  have hl_gt_dvd : ∀ l, r < l → (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ l * fwdDiffPow l r := by
    intro l hrl
    obtain ⟨q, hq⟩ := factorial_dvd_fwdDiffPow l r
    rw [hq]
    have hpow : (p : ℤ) ^ l = (p : ℤ) ^ (r + 1) * (p : ℤ) ^ (l - (r + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hrl]
    rw [hpow, pow_succ]
    have h1 : (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ r * (p : ℤ) * (r.factorial : ℤ) := by
      rw [pow_succ]
      calc (p : ℤ) ^ E * (p : ℤ) ∣ ((p : ℤ) ^ r * (r.factorial : ℤ)) * (p : ℤ) :=
            mul_dvd_mul_right hpE_dvd (p : ℤ)
        _ = (p : ℤ) ^ r * (p : ℤ) * (r.factorial : ℤ) := by ring
    calc (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ r * (p : ℤ) * (r.factorial : ℤ) := h1
      _ ∣ ((p : ℤ) ^ r * (p : ℤ) * (r.factorial : ℤ)) * ((p : ℤ) ^ (l - (r + 1)) * q) :=
          dvd_mul_right _ _
      _ = (p : ℤ) ^ r * (p : ℤ) * (p : ℤ) ^ (l - (r + 1)) * ((r.factorial : ℤ) * q) := by ring
  -- Helper: relate `∑ a ∈ range p, (a : ℤ)^N` mod `p` to `∑ a : ZMod p, a^N`
  have hsum_cast : ∀ N : ℕ,
      ((∑ a ∈ Finset.range p, (a : ℤ) ^ N : ℤ) : ZMod p) = ∑ a : ZMod p, a ^ N := by
    intro N
    push_cast
    refine Finset.sum_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_range] at ha₁ ha₂
      have h1 : ((a₁ : ZMod p)).val = a₁ := ZMod.val_natCast_of_lt ha₁
      have h2 : ((a₂ : ZMod p)).val = a₂ := ZMod.val_natCast_of_lt ha₂
      rw [← h1, ← h2, heq]
    · intro b _
      exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro _ _; simp
  -- Step A: For all `k < d`, `(p : ℤ) ^ (E + 1) ∣ (d.choose k : ℤ) * M k`
  have hlow_dvd : ∀ k < d, (p : ℤ) ^ (E + 1) ∣ (d.choose k : ℤ) * M k := by
    intro k hk
    rw [hM_expand k, Finset.mul_sum]
    refine Finset.dvd_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    by_cases hlt : l < r
    · rw [fwdDiffPow_eq_zero_of_lt hlt, mul_zero, mul_zero]
      exact dvd_zero _
    · by_cases hgt : r < l
      · have hdiv := hl_gt_dvd l hgt
        calc (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ l * fwdDiffPow l r := hdiv
          _ ∣ ((d.choose k : ℤ) * (k.choose l : ℤ) *
                ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - l))) *
              ((p : ℤ) ^ l * fwdDiffPow l r) := dvd_mul_left _ _
          _ = (d.choose k : ℤ) * ((k.choose l : ℤ) * (p : ℤ) ^ l *
                (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - l))) * fwdDiffPow l r) := by
              ring
      · have hlr : l = r := by omega
        subst hlr
        rw [fwdDiffPow_self]
        have hrk : r ≤ k := by omega
        have hch : d.choose k * k.choose r = d.choose r * s.choose (k - r) :=
          Nat.choose_mul hrk
        have hchZ : (d.choose k : ℤ) * (k.choose r : ℤ) =
            (d.choose r : ℤ) * (s.choose (k - r) : ℤ) := by exact_mod_cast hch
        -- Show `p ∣ (s.choose (k - r)) * ∑ a < p, a ^ (p - 1 - h + (k - r))`
        have hp_dvd_prod : (p : ℤ) ∣ (s.choose (k - r) : ℤ) *
            ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast, hsum_cast]
          by_cases hch0 : p ∣ s.choose (k - r)
          · have : ((s.choose (k - r) : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ p).2 hch0
            simp [this]
          · have hdig_le : ∀ i, (k - r) / p ^ i % p ≤ s / p ^ i % p :=
              (not_dvd_choose_iff_digits_le s (k - r)).1 hch0
            have hu_lt_s : k - r < s := by omega
            have hds_lt : digitSum p (k - r) < h :=
              digitSum_lt_of_digits_le_of_lt hp2 hdig_le hu_lt_s
            rw [zmod_sum_pow_eq]
            split_ifs with hcond
            · exfalso
              rcases hcond with ⟨hpos, hdvd_pm1⟩
              have hmod : p - 1 - h + (k - r) ≡ p - 1 - h + digitSum p (k - r) [MOD (p - 1)] :=
                Nat.ModEq.add_left (p - 1 - h) (modEq_digitSum hp2 (k - r))
              have hdiv_t : (p - 1) ∣ p - 1 - h + digitSum p (k - r) := by
                rw [Nat.dvd_iff_mod_eq_zero] at hdvd_pm1 ⊢
                rw [← hmod]; exact hdvd_pm1
              have ht_lt : p - 1 - h + digitSum p (k - r) < p - 1 := by omega
              have ht0 : p - 1 - h + digitSum p (k - r) = 0 :=
                Nat.eq_zero_of_dvd_of_lt hdiv_t ht_lt
              have hu0 : digitSum p (k - r) = 0 := by omega
              have hkr0 : k - r = 0 := by
                have h1 := eq_sum_digits_pow (b := p) (k - r)
                have h2 : ∑ i ∈ Finset.range (Nat.digits p (k - r)).length,
                    (Nat.digits p (k - r)).getD i 0 = 0 := by
                  rw [← digitSum_eq_sum_range]; exact hu0
                rw [h1]
                refine Finset.sum_eq_zero fun i hi => ?_
                have hi0 : (Nat.digits p (k - r)).getD i 0 = 0 :=
                  (Finset.sum_eq_zero_iff.1 h2) i hi
                rw [hi0, zero_mul]
              omega
            · simp
        rw [pow_succ]
        have hrew : (d.choose k : ℤ) * ((k.choose r : ℤ) * (p : ℤ) ^ r *
            (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r))) * (r.factorial : ℤ)) =
            (d.choose r : ℤ) * (((p : ℤ) ^ r * (r.factorial : ℤ)) *
              ((s.choose (k - r) : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r)))) := by
          calc (d.choose k : ℤ) * ((k.choose r : ℤ) * (p : ℤ) ^ r *
                (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r))) * (r.factorial : ℤ))
              = ((d.choose k : ℤ) * (k.choose r : ℤ)) * ((p : ℤ) ^ r * (r.factorial : ℤ)) *
                (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r))) := by ring
            _ = ((d.choose r : ℤ) * (s.choose (k - r) : ℤ)) * ((p : ℤ) ^ r * (r.factorial : ℤ)) *
                (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r))) := by rw [hchZ]
            _ = (d.choose r : ℤ) * (((p : ℤ) ^ r * (r.factorial : ℤ)) *
                ((s.choose (k - r) : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (k - r)))) := by
                ring
        rw [hrew]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hpE_dvd hp_dvd_prod) _
  -- Step B: At `k = d`, `¬ (p : ℤ) ^ (E + 1) ∣ M d`
  have htop_not_dvd : ¬ (p : ℤ) ^ (E + 1) ∣ M d := by
    rw [hM_expand d]
    have hr_mem : r ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have herase_dvd : (p : ℤ) ^ (E + 1) ∣ ∑ l ∈ (Finset.range (d + 1)).erase r,
        (d.choose l : ℤ) * (p : ℤ) ^ l *
          (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (d - l))) * fwdDiffPow l r := by
      refine Finset.dvd_sum fun l hl => ?_
      have hne : l ≠ r := Finset.ne_of_mem_erase hl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [fwdDiffPow_eq_zero_of_lt hlt, mul_zero]
        exact dvd_zero _
      · calc (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ l * fwdDiffPow l r := hl_gt_dvd l hgt
          _ ∣ ((d.choose l : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (d - l))) *
              ((p : ℤ) ^ l * fwdDiffPow l r) := dvd_mul_left _ _
          _ = (d.choose l : ℤ) * (p : ℤ) ^ l *
              (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + (d - l))) * fwdDiffPow l r := by ring
    intro hsum_dvd
    have hr_dvd : (p : ℤ) ^ (E + 1) ∣
        (d.choose r : ℤ) * (p : ℤ) ^ r *
          (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s)) * fwdDiffPow r r := by
      have := dvd_sub hsum_dvd herase_dvd
      simpa only [add_sub_cancel_right] using this
    rw [fwdDiffPow_self] at hr_dvd
    -- Show `¬ (p : ℤ) ∣ d.choose r` and `¬ (p : ℤ) ∣ ∑ a < p, a ^ (p - 1 - h + s)`
    have hnd_ch : ¬ (p : ℤ) ∣ (d.choose r : ℤ) := by
      intro hd
      exact not_dvd_choose_excessRadixSum (p := p) d (by exact_mod_cast hd)
    have hnd_sum : ¬ (p : ℤ) ∣ ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hsum_cast, zmod_sum_pow_eq]
      have hNpos : 0 < p - 1 - h + s := by
        by_cases hh : h < p - 1
        · omega
        · have hheq : h = p - 1 := by omega
          have hs_pos : 0 < s := by
            by_contra hs0
            simp at hs0
            have : h = 0 := by simp [h, hs0, digitSum]
            omega
          omega
      have hNdvd : (p - 1) ∣ p - 1 - h + s := by
        have hmod : p - 1 - h + s ≡ p - 1 - h + h [MOD (p - 1)] :=
          Nat.ModEq.add_left (p - 1 - h) (modEq_digitSum hp2 s)
        have heq : p - 1 - h + h = p - 1 := Nat.sub_add_cancel hh_le
        rw [heq] at hmod
        rw [Nat.dvd_iff_mod_eq_zero, hmod, Nat.mod_self]
      simp only [hNpos, hNdvd, and_self, ↓reduceIte]
      exact neg_ne_zero.2 one_ne_zero
    -- Factor out `p ^ E` from `p ^ r * r!` and cancel coprime factors
    obtain ⟨q, hq⟩ := hpE_dvd
    have hrew : (d.choose r : ℤ) * (p : ℤ) ^ r *
        (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s)) * (r.factorial : ℤ) =
        (p : ℤ) ^ E * (q * ((d.choose r : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s))) := by
      calc (d.choose r : ℤ) * (p : ℤ) ^ r *
            (∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s)) * (r.factorial : ℤ)
          = ((p : ℤ) ^ r * (r.factorial : ℤ)) *
              ((d.choose r : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s)) := by ring
        _ = ((p : ℤ) ^ E * q) *
              ((d.choose r : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s)) := by rw [hq]
        _ = (p : ℤ) ^ E * (q * ((d.choose r : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s))) := by
              ring
    rw [hrew, pow_succ] at hr_dvd
    have hpE_ne : (p : ℤ) ^ E ≠ 0 := pow_ne_zero E (by exact_mod_cast hp.out.ne_zero)
    have hp_dvd_prod : (p : ℤ) ∣ q * ((d.choose r : ℤ) * ∑ a ∈ Finset.range p, (a : ℤ) ^ (p - 1 - h + s)) :=
      (mul_dvd_mul_iff_left hpE_ne).1 hr_dvd
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
    rcases hp_primeZ.dvd_or_dvd hp_dvd_prod with hq_dvd | hprod_dvd
    · apply hpE1_not_dvd
      rw [hq, pow_succ]
      exact mul_dvd_mul_left ((p : ℤ) ^ E) hq_dvd
    · rcases hp_primeZ.dvd_or_dvd hprod_dvd with hch_dvd | hsum_dvd'
      · exact hnd_ch hch_dvd
      · exact hnd_sum hsum_dvd'
  -- Step C: Scale weights by `p ^ (m - (E + 1))` and push forward to `ZMod (p ^ m)`
  set t := m - (E + 1)
  have htm : t + (E + 1) = m := by omega
  let f : ℕ × ℕ → ZMod (p ^ m) := fun x => (shiftZ x : ZMod (p ^ m))
  let A : Finset (ZMod (p ^ m)) := grid.image f
  let w : ZMod (p ^ m) → ZMod (p ^ m) := fun b =>
    ∑ x ∈ grid.filter (fun x => f x = b), (((p : ℤ) ^ t * wtZ x : ℤ) : ZMod (p ^ m))
  let γ : ZMod (p ^ m) := (((p : ℤ) ^ t * M d : ℤ) : ZMod (p ^ m))
  have hmoment : ∀ k : ℕ, ∑ b ∈ A, w b * b ^ k = (((p : ℤ) ^ t * M k : ℤ) : ZMod (p ^ m)) := by
    intro k
    have h1 : ∀ b ∈ A, w b * b ^ k =
        ∑ x ∈ grid.filter (fun x => f x = b),
          (((p : ℤ) ^ t * wtZ x * (shiftZ x) ^ k : ℤ) : ZMod (p ^ m)) := by
      intro b _
      dsimp only [w]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_filter] at hx
      rw [← hx.2]
      dsimp only [f]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx)]
    dsimp only [M]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x _ => by ring
  refine ⟨γ, A, w, ?_, ?_, ?_⟩
  · intro hγ0
    dsimp only [γ] at hγ0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ0
    have hpow : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ t * (p : ℤ) ^ (E + 1) := by
      push_cast
      rw [← pow_add, htm]
    rw [hpow] at hγ0
    have hpt_ne : (p : ℤ) ^ t ≠ 0 := pow_ne_zero t (by exact_mod_cast hp.out.ne_zero)
    exact htop_not_dvd ((mul_dvd_mul_iff_left hpt_ne).1 hγ0)
  · intro k hk
    rw [hmoment k]
    have hdvd_k : ((p ^ m : ℕ) : ℤ) ∣ (d.choose k : ℤ) * ((p : ℤ) ^ t * M k) := by
      push_cast
      rw [← htm, pow_add]
      calc (p : ℤ) ^ t * (p : ℤ) ^ (E + 1)
          ∣ (p : ℤ) ^ t * ((d.choose k : ℤ) * M k) := mul_dvd_mul_left _ (hlow_dvd k hk)
        _ = (d.choose k : ℤ) * ((p : ℤ) ^ t * M k) := by ring
    have h0 : (((d.choose k : ℤ) * ((p : ℤ) ^ t * M k) : ℤ) : ZMod (p ^ m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd_k
    simpa [Int.cast_mul, Int.cast_natCast] using h0
  · exact hmoment d

/-- Upper bound on the `p`-adic fixed divisor of monic binomially constrained integer polynomials:
for every `c : ℕ → ℤ` with `c d = 1`, `p ^ (shiftPrecisionExp p d + 1)` cannot divide
`∑ k ≤ d, d.choose k * c k * x ^ k` for all `x : ℤ`. -/
theorem binomPoly_fixedDivisor_padic_upper {p d : ℕ} [hp : Fact p.Prime]
    (c : ℕ → ℤ) (hc : c d = 1) :
    ∃ x : ℤ, ¬ ((p : ℤ) ^ (shiftPrecisionExp p d + 1) ∣
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) := by
  by_contra hall
  push Not at hall
  obtain ⟨γ, A, w, hγne, hA⟩ :=
    exists_nonzero_shiftAnnihilator_of_ge (p := p) (d := d) (m := shiftPrecisionExp p d + 1) le_rfl
  exact hγne (shiftAnnihilator_target_eq_zero_of_dvd_binomPoly hc hall hA)

/-! ## Section 3: The `p`-Local Subring `ℤ_(p)` & General `p = 2` Obstructing Polynomial -/

/-- The `p`-local subring `ℤ_(p) = {q : ℚ | ¬ p ∣ q.den}` of `ℚ`. -/
def pLocalSubring (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' := by
    intro a b ha hb hdvd
    have hmul : p ∣ a.den * b.den := dvd_trans hdvd (Rat.mul_den_dvd a b)
    rcases hp.out.dvd_mul.1 hmul with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' := by
    change ¬ p ∣ (1 : ℚ).den
    simpa using hp.out.not_dvd_one
  add_mem' := by
    intro a b ha hb hdvd
    have hadd : p ∣ a.den * b.den := dvd_trans hdvd (Rat.add_den_dvd a b)
    rcases hp.out.dvd_mul.1 hadd with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' := by
    change ¬ p ∣ (0 : ℚ).den
    simpa using hp.out.not_dvd_one
  neg_mem' := by
    intro a ha
    change ¬ p ∣ (-a).den
    simpa [Rat.neg_den] using ha

lemma den_dvd_of_eq_int_div_nat {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (heq : q = (a : ℚ) / (b : ℚ)) : q.den ∣ b := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hmulQ : ((q.num * (b : ℤ) : ℤ) : ℚ) = ((a * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    have h1 : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    have h2 : q * (b : ℚ) = (a : ℚ) := by rw [heq, div_mul_cancel₀ _ hbQ]
    calc (q.num : ℚ) * (b : ℚ) = (q * (q.den : ℚ)) * (b : ℚ) := by rw [h1]
      _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [h2]
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := Int.cast_injective hmulQ
  have hdvdZ : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have h1 : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have h2 : IsCoprime (q.den : ℤ) (q.num.natAbs : ℤ) := h1.isCoprime
    rcases Int.natAbs_eq q.num with hpos | hneg
    · rwa [← hpos] at h2
    · rw [hneg]
      exact h2.neg_right
  have hdvd_bZ : (q.den : ℤ) ∣ (b : ℤ) := hcop.dvd_of_dvd_mul_left hdvdZ
  exact_mod_cast hdvd_bZ

lemma int_div_nat_mem_pLocalSubring {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) : (a : ℚ) / (b : ℚ) ∈ pLocalSubring p := by
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero p)
  intro hdvd
  exact hb (dvd_trans hdvd (den_dvd_of_eq_int_div_nat hb0 rfl))

lemma nat_div_mem_pLocalSubring_of_multiplicity {p : ℕ} [hp : Fact p.Prime] {a b : ℕ}
    (hb : b ≠ 0) (h : multiplicity p b ≤ multiplicity p a) :
    (a : ℚ) / (b : ℚ) ∈ pLocalSubring p := by
  by_cases ha : a = 0
  · subst ha; simp
  · set k := multiplicity p b
    have hpk_b : p ^ k ∣ b := (multiplicity_dvd_iff k b).2 (Or.inr le_rfl)
    have hpk_a : p ^ k ∣ a := (multiplicity_dvd_iff k a).2 (Or.inr h)
    obtain ⟨b', hb'⟩ := hpk_b
    obtain ⟨a', ha'⟩ := hpk_a
    have hnd_b' : ¬ p ∣ b' := by
      intro hdvd
      have hk1 : p ^ (k + 1) ∣ b := by
        rw [hb', pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ k) hdvd
      rcases (multiplicity_dvd_iff (k + 1) b).1 hk1 with h0 | hle
      · exact hb h0
      · omega
    have hpk_ne : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)
    have heq : (a : ℚ) / (b : ℚ) = ((a' : ℤ) : ℚ) / (b' : ℚ) := by
      rw [ha', hb']
      push_cast
      rw [mul_div_mul_left _ _ hpk_ne]
    rw [heq]
    exact int_div_nat_mem_pLocalSubring hnd_b'

/-- Helper: computing `(q.num : ZMod p) * (q.den : ZMod p)⁻¹` from any fraction `q = a / b` with
`¬ p ∣ b`. -/
private lemma modP_aux_eq_of_eq_div {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : q ∈ pLocalSubring p) {a : ℤ} {b : ℕ} (hb : ¬ p ∣ b) (heq : q = (a : ℚ) / (b : ℚ)) :
    (q.num : ZMod p) * (q.den : ZMod p)⁻¹ = (a : ZMod p) * (b : ZMod p)⁻¹ := by
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero p)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb0
  have hmulQ : ((q.num * (b : ℤ) : ℤ) : ℚ) = ((a * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    have h1 : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    have h2 : q * (b : ℚ) = (a : ℚ) := by rw [heq, div_mul_cancel₀ _ hbQ]
    calc (q.num : ℚ) * (b : ℚ) = (q * (q.den : ℚ)) * (b : ℚ) := by rw [h1]
      _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [h2]
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := Int.cast_injective hmulQ
  have hmulP : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congr_arg (Int.cast (R := ZMod p)) hmulZ
    simpa [Int.cast_mul, Int.cast_natCast] using this
  have hden_ne : (q.den : ZMod p) ≠ 0 := by
    intro h0
    exact hq ((ZMod.natCast_eq_zero_iff q.den p).1 h0)
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0
    exact hb ((ZMod.natCast_eq_zero_iff b p).1 h0)
  calc (q.num : ZMod p) * (q.den : ZMod p)⁻¹
      = (q.num : ZMod p) * (q.den : ZMod p)⁻¹ * ((b : ZMod p) * (b : ZMod p)⁻¹) := by
        rw [mul_inv_cancel₀ hb_ne, mul_one]
    _ = ((q.num : ZMod p) * (b : ZMod p)) * (q.den : ZMod p)⁻¹ * (b : ZMod p)⁻¹ := by ring
    _ = ((a : ZMod p) * (q.den : ZMod p)) * (q.den : ZMod p)⁻¹ * (b : ZMod p)⁻¹ := by rw [hmulP]
    _ = (a : ZMod p) * (b : ZMod p)⁻¹ := by
        rw [mul_assoc (a : ZMod p), mul_inv_cancel₀ hden_ne, mul_one]

/-- Canonical reduction homomorphism `modP : ℤ_(p) →+* ZMod p`. -/
def modP (p : ℕ) [hp : Fact p.Prime] : pLocalSubring p →+* ZMod p where
  toFun q := (q.1.num : ZMod p) * (q.1.den : ZMod p)⁻¹
  map_one' := by simp
  map_zero' := by simp
  map_mul' := by
    intro x y
    have hnd : ¬ p ∣ x.1.den * y.1.den := by
      intro hdvd
      rcases hp.out.dvd_mul.1 hdvd with h1 | h2
      · exact x.2 h1
      · exact y.2 h2
    have heq : (x * y : pLocalSubring p).1 =
        ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
      change x.1 * y.1 = _
      push_cast
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      ring
    rw [modP_aux_eq_of_eq_div (x * y).2 hnd heq]
    push_cast
    rw [mul_inv]
    ring
  map_add' := by
    intro x y
    have hnd : ¬ p ∣ x.1.den * y.1.den := by
      intro hdvd
      rcases hp.out.dvd_mul.1 hdvd with h1 | h2
      · exact x.2 h1
      · exact y.2 h2
    have hx_ne : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.1.den_nz
    have hy_ne : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.1.den_nz
    have heq : (x + y : pLocalSubring p).1 =
        ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
          ((x.1.den * y.1.den : ℕ) : ℚ) := by
      change x.1 + y.1 = _
      push_cast
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      field_simp
    rw [modP_aux_eq_of_eq_div (x + y).2 hnd heq]
    have hxP : (x.1.den : ZMod p) ≠ 0 := fun h0 => x.2 ((ZMod.natCast_eq_zero_iff _ p).1 h0)
    have hyP : (y.1.den : ZMod p) ≠ 0 := fun h0 => y.2 ((ZMod.natCast_eq_zero_iff _ p).1 h0)
    push_cast
    rw [mul_inv, add_mul]
    congr 1
    · calc (x.1.num : ZMod p) * (y.1.den : ZMod p) * ((x.1.den : ZMod p)⁻¹ * (y.1.den : ZMod p)⁻¹)
          = (x.1.num : ZMod p) * (x.1.den : ZMod p)⁻¹ *
              ((y.1.den : ZMod p) * (y.1.den : ZMod p)⁻¹) := by ring
        _ = (x.1.num : ZMod p) * (x.1.den : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hyP, mul_one]
    · calc (y.1.num : ZMod p) * (x.1.den : ZMod p) * ((x.1.den : ZMod p)⁻¹ * (y.1.den : ZMod p)⁻¹)
          = (y.1.num : ZMod p) * (y.1.den : ZMod p)⁻¹ *
              ((x.1.den : ZMod p) * (x.1.den : ZMod p)⁻¹) := by ring
        _ = (y.1.num : ZMod p) * (y.1.den : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hxP, mul_one]

lemma modP_eq_of_eq_div {p : ℕ} [hp : Fact p.Prime] (q : pLocalSubring p)
    {a : ℤ} {b : ℕ} (hb : ¬ p ∣ b) (heq : (q : ℚ) = (a : ℚ) / (b : ℚ)) :
    modP p q = (a : ZMod p) * (b : ZMod p)⁻¹ :=
  modP_aux_eq_of_eq_div q.2 hb heq

lemma isUnit_pLocalSubring_iff {p : ℕ} [hp : Fact p.Prime] {q : pLocalSubring p} :
    IsUnit q ↔ modP p q ≠ 0 := by
  constructor
  · intro hu h0
    have hu' : IsUnit (modP p q) := hu.map (modP p)
    rw [h0] at hu'
    exact not_isUnit_zero hu'
  · intro hne
    have hnum_ne : (q.1.num : ZMod p) ≠ 0 := by
      intro h0
      apply hne
      change (q.1.num : ZMod p) * (q.1.den : ZMod p)⁻¹ = 0
      rw [h0, zero_mul]
    have hnd_num : ¬ (p : ℤ) ∣ q.1.num := by
      intro hdvd
      exact hnum_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd)
    have hnum0 : q.1.num ≠ 0 := fun h0 => hnd_num (h0 ▸ dvd_zero _)
    have hq0 : q.1 ≠ 0 := by
      intro h0
      rw [h0] at hnum0
      exact hnum0 rfl
    have hnd_abs : ¬ p ∣ q.1.num.natAbs := by
      intro hdvd
      exact hnd_num (Int.natCast_dvd.2 hdvd)
    have hinv_mem : q.1⁻¹ ∈ pLocalSubring p := by
      have heq : q.1⁻¹ = ((if 0 ≤ q.1.num then (q.1.den : ℤ) else -(q.1.den : ℤ) : ℤ) : ℚ) /
          (q.1.num.natAbs : ℚ) := by
        have h1 : q.1 = (q.1.num : ℚ) / (q.1.den : ℚ) := (Rat.num_div_den q.1).symm
        conv_lhs => rw [h1, inv_div]
        split_ifs with hge
        · have habs : ((q.1.num.natAbs : ℤ) : ℚ) = (q.1.num : ℚ) := by
            rw [Int.natAbs_of_nonneg hge]
          simp only [Int.cast_natCast] at habs ⊢
          rw [habs]
        · push Not at hge
          have habs : ((q.1.num.natAbs : ℤ) : ℚ) = -(q.1.num : ℚ) := by
            rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hge), Int.cast_neg]
          simp only [Int.cast_natCast, Int.cast_neg] at habs ⊢
          rw [habs, div_neg, neg_div, neg_neg]
      rw [heq]
      exact int_div_nat_mem_pLocalSubring hnd_abs
    refine isUnit_iff_exists_inv.2 ⟨⟨q.1⁻¹, hinv_mem⟩, ?_⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ hq0

/-- Every element of `ℤ_(p)` can be approximated by an integer modulo `p ^ E` in `ℤ_(p)`. -/
lemma exists_int_sub_dvd_pow {p : ℕ} [hp : Fact p.Prime] (q : pLocalSubring p) (E : ℕ) :
    ∃ z : ℤ, ((p : pLocalSubring p) ^ E) ∣ (q - (z : pLocalSubring p)) := by
  have hcop : Nat.Coprime q.1.den (p ^ E) :=
    (hp.out.coprime_iff_not_dvd.2 q.2).symm.pow_right E
  have hbez := Nat.gcd_eq_gcd_ab q.1.den (p ^ E)
  rw [hcop.gcd_eq_one] at hbez
  let u : ℤ := Nat.gcdA q.1.den (p ^ E)
  let v : ℤ := Nat.gcdB q.1.den (p ^ E)
  have huv : (q.1.den : ℤ) * u + ((p ^ E : ℕ) : ℤ) * v = 1 := by
    simpa [u, v] using hbez.symm
  refine ⟨u * q.1.num, ?_⟩
  have hw_mem : ((q.1.num * v : ℤ) : ℚ) / (q.1.den : ℚ) ∈ pLocalSubring p :=
    int_div_nat_mem_pLocalSubring q.2
  refine ⟨⟨((q.1.num * v : ℤ) : ℚ) / (q.1.den : ℚ), hw_mem⟩, ?_⟩
  apply Subtype.ext
  change q.1 - ((u * q.1.num : ℤ) : ℚ) = ((p : ℚ) ^ E) * (((q.1.num * v : ℤ) : ℚ) / (q.1.den : ℚ))
  have hdenQ : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.1.den_nz
  have huvQ : (q.1.den : ℚ) * (u : ℚ) + (p : ℚ) ^ E * (v : ℚ) = 1 := by
    exact_mod_cast huv
  conv_lhs =>
    arg 1
    rw [← Rat.num_div_den q.1]
  push_cast
  field_simp
  linear_combination (q.1.num : ℚ) * huvQ.symm

/-- If `p ^ E` divides an integer `z` in `ℤ_(p)`, then `(p : ℤ) ^ E ∣ z` in `ℤ`. -/
lemma intCast_dvd_pow_of_pLocalSubring {p : ℕ} [hp : Fact p.Prime] {z : ℤ} {E : ℕ}
    (hdvd : ((p : pLocalSubring p) ^ E) ∣ (z : pLocalSubring p)) :
    (p : ℤ) ^ E ∣ z := by
  rcases hdvd with ⟨w, hw⟩
  have hwQ : (z : ℚ) = (p : ℚ) ^ E * w.1 := by
    simpa using congr_arg Subtype.val hw
  have hdenQ : (w.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w.1.den_nz
  have hmulQ : ((z * (w.1.den : ℤ) : ℤ) : ℚ) = (((p : ℤ) ^ E * w.1.num : ℤ) : ℚ) := by
    push_cast
    rw [hwQ, mul_assoc, Rat.mul_den_eq_num]
  have hmulZ : z * (w.1.den : ℤ) = (p : ℤ) ^ E * w.1.num := Int.cast_injective hmulQ
  have hcop : IsCoprime ((p : ℤ) ^ E) (w.1.den : ℤ) := by
    have h1 : Nat.Coprime (p ^ E) w.1.den := (hp.out.coprime_iff_not_dvd.2 w.2).pow_left E
    exact_mod_cast h1.isCoprime
  have hdvd_prod : (p : ℤ) ^ E ∣ z * (w.1.den : ℤ) := ⟨w.1.num, hmulZ⟩
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

/-! ### `p`-local monic binomial normalization and closure properties -/

/-- A polynomial `f ∈ ℚ[X]` is `p`-locally binomially normalized of degree `d` (monic) if
`f(X) = ∑ k ≤ d, d.choose k * c k * X ^ k` with `c k ∈ ℤ_(p)` and `c d = 1`. -/
def IsBinomNormalized (p d : ℕ) [Fact p.Prime] (f : Polynomial ℚ) : Prop :=
  ∃ c : ℕ → pLocalSubring p, c d = 1 ∧
    f = ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k

/-- Translation preserves `p`-local monic binomial normalization. -/
lemma IsBinomNormalized.comp_add_C {p d : ℕ} [Fact p.Prime] {f : Polynomial ℚ}
    (hf : IsBinomNormalized p d f) (t : pLocalSubring p) :
    IsBinomNormalized p d (f.comp (Polynomial.X + Polynomial.C (t : ℚ))) := by
  rcases hf with ⟨c, hcd, rfl⟩
  let c' : ℕ → pLocalSubring p := fun j =>
    ∑ k ∈ Finset.Icc j d, (((d - j).choose (k - j) : ℕ) : pLocalSubring p) * c k * t ^ (k - j)
  refine ⟨c', ?_, ?_⟩
  · dsimp only [c']
    simp [hcd]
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
    -- Swap sums over `k ∈ range (d + 1)` and `j ≤ k`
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

/-- Carry-free binomial identity for products:
`a.choose i * b.choose j * (a + b).choose a = (a + b).choose (i + j) * (i + j).choose i * (a + b - (i + j)).choose (a - i)`. -/
private lemma choose_mul_choose_mul_choose_add {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    a.choose i * b.choose j * (a + b).choose a =
      (a + b).choose (i + j) * (i + j).choose i * (a + b - (i + j)).choose (a - i) := by
  have hne : i.factorial * (a - i).factorial * j.factorial * (b - j).factorial *
      a.factorial * b.factorial ≠ 0 := by
    positivity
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

/-- Products of degrees `a` and `b` preserve `p`-local monic binomial normalization whenever
`¬ p ∣ (a + b).choose a` (carry-free addition mod `p`). -/
lemma IsBinomNormalized.mul_of_not_dvd_choose {p a b : ℕ} [hp : Fact p.Prime]
    {f g : Polynomial ℚ} (hf : IsBinomNormalized p a f) (hg : IsBinomNormalized p b g)
    (hcf : ¬ p ∣ (a + b).choose a) :
    IsBinomNormalized p (a + b) (f * g) := by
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
    have h2 := congr_arg Subtype.val h1
    simpa using h2
  have hch_ne : ((a + b).choose a : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinv_mul
    exact zero_ne_one hinv_mul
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
    exact Units.inv_mul u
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
    have hbi := choose_mul_choose_mul_choose_add (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj)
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

/-! ### Elementary finite-sum recurrence for `L_n(X) = ∏_{i < n} (X - 2 i)` at `p = 2` -/

/-- Recursive `2`-local coefficient kernel `aTwo n k` for `L_n(X) = ∏_{i < n} (X - 2 i)`:
`L_n(X) = ∑ k ≤ n, n.choose k * (n - k)! * aTwo n k * X ^ k`. -/
def aTwo : ℕ → ℕ → ℚ
  | n, 0 => if n = 0 then 1 else 0
  | n, k + 1 =>
    ∑ m ∈ Finset.Icc 1 n,
      ((-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (m - 1) / (m : ℚ)) * aTwo (n - m) k

private def gTwo (m : ℕ) : ℚ := (-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (m - 1) / (m : ℚ)

private lemma gTwo_one : gTwo 1 = 1 := by simp [gTwo]

private lemma gTwo_recurrence {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℚ) * gTwo (m + 1) + 2 * (m : ℚ) * gTwo m = 0 := by
  unfold gTwo
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
  rw [mul_div_cancel₀ _ hm1, mul_assoc 2, mul_div_cancel₀ _ hm0, hsub, pow_succ, pow_succ]
  ring

private lemma gTwo_mem_twoLocal {m : ℕ} (hm : 1 ≤ m) : gTwo m ∈ pLocalSubring 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold gTwo
  have hval : multiplicity 2 m ≤ m - 1 := by
    have hdvd : 2 ^ multiplicity 2 m ∣ m :=
      (multiplicity_dvd_iff (multiplicity 2 m) m).2 (Or.inr le_rfl)
    have hle : 2 ^ multiplicity 2 m ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hlt : multiplicity 2 m < 2 ^ multiplicity 2 m := Nat.lt_two_pow_self
    omega
  have hmult : multiplicity 2 m ≤ multiplicity 2 (2 ^ (m - 1)) := by
    rw [Nat.multiplicity_prime_pow]
    exact hval
  have hpos_mem : ((2 ^ (m - 1) : ℕ) : ℚ) / (m : ℚ) ∈ pLocalSubring 2 :=
    nat_div_mem_pLocalSubring_of_multiplicity (by omega) hmult
  have hsign : ((-1 : ℚ) ^ (m - 1)) ∈ pLocalSubring 2 :=
    pow_mem (neg_mem (pLocalSubring 2).one_mem) _
  have heq : (-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (m - 1) / (m : ℚ) =
      (-1 : ℚ) ^ (m - 1) * (((2 ^ (m - 1) : ℕ) : ℚ) / (m : ℚ)) := by
    push_cast; ring
  rw [heq]
  exact (pLocalSubring 2).mul_mem hsign hpos_mem

lemma aTwo_eq_zero_of_lt {n k : ℕ} (h : n < k) : aTwo n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [aTwo]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [ih (by omega), mul_zero]

lemma aTwo_self (n : ℕ) : aTwo n n = 1 := by
  induction n with
  | zero => simp [aTwo]
  | succ n ih =>
    simp only [aTwo]
    rw [Finset.sum_eq_single 1]
    · simp [ih]
    · intro m hm hm1
      rw [Finset.mem_Icc] at hm
      rw [aTwo_eq_zero_of_lt (by omega), mul_zero]
    · intro h1
      exact absurd (Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos n⟩) h1

/-- Every kernel coefficient `aTwo n k` is `2`-local (`aTwo n k ∈ ℤ_(2)`). -/
lemma aTwo_mem_twoLocal (n k : ℕ) : aTwo n k ∈ pLocalSubring 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction k generalizing n with
  | zero =>
    simp only [aTwo]
    split_ifs
    · exact (pLocalSubring 2).one_mem
    · exact (pLocalSubring 2).zero_mem
  | succ k ih =>
    simp only [aTwo]
    refine sum_mem fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    exact (pLocalSubring 2).mul_mem (gTwo_mem_twoLocal hm.1) (ih (n - m))

/-- Elementary recurrence for `aTwo`:
`(n + 1) * aTwo (n + 1) (k + 1) + 2 * n * aTwo n (k + 1) = (k + 1) * aTwo n k`. -/
lemma aTwo_recurrence (n k : ℕ) :
    ((n + 1 : ℕ) : ℚ) * aTwo (n + 1) (k + 1) + (2 * (n : ℚ)) * aTwo n (k + 1) =
      ((k + 1 : ℕ) : ℚ) * aTwo n k := by
  induction k generalizing n with
  | zero =>
    have ha1 : ∀ N : ℕ, aTwo N 1 = if N = 0 then 0 else gTwo N := by
      intro N
      cases N with
      | zero => simp [aTwo]
      | succ N =>
        simp only [aTwo, Nat.succ_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single (N + 1)]
        · simp [gTwo]
        · intro m hm hmne
          rw [Finset.mem_Icc] at hm
          have hne0 : N + 1 - m ≠ 0 := by omega
          simp [hne0]
        · intro hmem
          exact absurd (Finset.mem_Icc.2 ⟨Nat.succ_pos N, le_rfl⟩) hmem
    rw [ha1 (n + 1), ha1 n]
    cases n with
    | zero => simp [aTwo, gTwo_one]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, aTwo, mul_zero]
      exact gTwo_recurrence (Nat.succ_pos n)
  | succ k ih =>
    -- Expand `aTwo (n + 1) (k + 2)` and `aTwo n (k + 2)` using `gTwo`
    have hL1 : ((n + 1 : ℕ) : ℚ) * aTwo (n + 1) (k + 2) =
        (∑ m ∈ Finset.Icc 1 (n + 1), (m : ℚ) * gTwo m * aTwo (n + 1 - m) (k + 1)) +
        (∑ m ∈ Finset.Icc 1 (n + 1), gTwo m * ((n + 1 - m : ℕ) : ℚ) * aTwo (n + 1 - m) (k + 1)) := by
      conv_lhs => rw [aTwo]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hcast : ((n + 1 : ℕ) : ℚ) = (m : ℚ) + ((n + 1 - m : ℕ) : ℚ) := by
        exact_mod_cast (Nat.add_sub_of_le hm.2).symm
      change ((n + 1 : ℕ) : ℚ) * (gTwo m * aTwo (n + 1 - m) (k + 1)) = _
      rw [hcast]; ring
    have hL2 : (2 * (n : ℚ)) * aTwo n (k + 2) =
        (∑ m ∈ Finset.Icc 1 n, (2 * (m : ℚ)) * gTwo m * aTwo (n - m) (k + 1)) +
        (∑ m ∈ Finset.Icc 1 n, gTwo m * (2 * ((n - m : ℕ) : ℚ)) * aTwo (n - m) (k + 1)) := by
      conv_lhs => rw [aTwo]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hcast : (n : ℚ) = (m : ℚ) + ((n - m : ℕ) : ℚ) := by
        exact_mod_cast (Nat.add_sub_of_le hm.2).symm
      change (2 * (n : ℚ)) * (gTwo m * aTwo (n - m) (k + 1)) = _
      rw [hcast]; ring
    -- Split `m = 1` from the first sum of `hL1`, and drop `m = n + 1` from the second sum of `hL1`
    have hS1 : ∑ m ∈ Finset.Icc 1 (n + 1), (m : ℚ) * gTwo m * aTwo (n + 1 - m) (k + 1) =
        aTwo n (k + 1) +
        ∑ j ∈ Finset.Icc 1 n, ((j + 1 : ℕ) : ℚ) * gTwo (j + 1) * aTwo (n - j) (k + 1) := by
      have hset : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, one_mul, gTwo_one, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; exact ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hm1 : m - 1 + 1 = m := by omega
        have hsub : n + 1 - m = n - (m - 1) := by omega
        rw [hm1, hsub]
    have hS2 : ∑ m ∈ Finset.Icc 1 (n + 1), gTwo m * ((n + 1 - m : ℕ) : ℚ) * aTwo (n + 1 - m) (k + 1) =
        ∑ m ∈ Finset.Icc 1 n, gTwo m * (((n - m + 1 : ℕ) : ℚ) * aTwo (n - m + 1) (k + 1)) := by
      have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hsub : n + 1 - m = n - m + 1 := by omega
      rw [hsub]; ring
    -- Pair up sums: first pair cancels by `gTwo_recurrence`, second pair gives `(k + 1) * aTwo n (k + 1)` by `ih`
    have hpair1 : (∑ j ∈ Finset.Icc 1 n, ((j + 1 : ℕ) : ℚ) * gTwo (j + 1) * aTwo (n - j) (k + 1)) +
        (∑ m ∈ Finset.Icc 1 n, (2 * (m : ℚ)) * gTwo m * aTwo (n - m) (k + 1)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have h0 := gTwo_recurrence hm.1
      calc ((m + 1 : ℕ) : ℚ) * gTwo (m + 1) * aTwo (n - m) (k + 1) +
            2 * (m : ℚ) * gTwo m * aTwo (n - m) (k + 1)
          = (((m + 1 : ℕ) : ℚ) * gTwo (m + 1) + 2 * (m : ℚ) * gTwo m) * aTwo (n - m) (k + 1) := by
            ring
        _ = 0 := by rw [h0, zero_mul]
    have hpair2 : (∑ m ∈ Finset.Icc 1 n, gTwo m * (((n - m + 1 : ℕ) : ℚ) * aTwo (n - m + 1) (k + 1))) +
        (∑ m ∈ Finset.Icc 1 n, gTwo m * (2 * ((n - m : ℕ) : ℚ)) * aTwo (n - m) (k + 1)) =
        ((k + 1 : ℕ) : ℚ) * aTwo n (k + 1) := by
      rw [← Finset.sum_add_distrib]
      simp only [aTwo]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hrec := ih (n - m)
      change gTwo m * (((n - m + 1 : ℕ) : ℚ) * aTwo (n - m + 1) (k + 1)) +
          gTwo m * (2 * ((n - m : ℕ) : ℚ)) * aTwo (n - m) (k + 1) =
        ((k + 1 : ℕ) : ℚ) * (gTwo m * aTwo (n - m) k)
      calc gTwo m * (((n - m + 1 : ℕ) : ℚ) * aTwo (n - m + 1) (k + 1)) +
            gTwo m * (2 * ((n - m : ℕ) : ℚ)) * aTwo (n - m) (k + 1)
          = gTwo m * (((n - m + 1 : ℕ) : ℚ) * aTwo (n - m + 1) (k + 1) +
              (2 * ((n - m : ℕ) : ℚ)) * aTwo (n - m) (k + 1)) := by ring
        _ = gTwo m * (((k + 1 : ℕ) : ℚ) * aTwo (n - m) k) := by rw [hrec]
        _ = ((k + 1 : ℕ) : ℚ) * (gTwo m * aTwo (n - m) k) := by ring
    rw [hL1, hL2, hS1, hS2]
    have hcast : ((k + 2 : ℕ) : ℚ) = 1 + ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    linarith [hpair1, hpair2]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [CommSemiring R] (N : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (f j) * Polynomial.X ^ j).coeff k =
      if k < N then f k else 0 := by
  change (Polynomial.lcoeff R k) (∑ j ∈ Finset.range N, Polynomial.C (f j) * Polynomial.X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]

/-- Exact expansion `∏_{i < n} (X - 2 i) = ∑_{k ≤ n} n.choose k * (n - k)! * aTwo n k * X ^ k`. -/
theorem prod_X_sub_two_mul_eq_sum_aTwo (n : ℕ) :
    ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (2 * (i : ℚ))) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℚ) * ((n - k).factorial : ℚ) * aTwo n k) * Polynomial.X ^ k := by
  induction n with
  | zero => simp [aTwo]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    ext k
    cases k with
    | zero =>
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
        coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
      simp only [Nat.zero_lt_succ, ↓reduceIte, aTwo, Nat.succ_ne_zero, mul_zero]
      cases n with
      | zero => simp
      | succ n => simp
    | succ k =>
      rw [Polynomial.coeff_mul_X_sub_C, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow,
        coeff_sum_C_mul_X_pow]
      by_cases hk : k + 1 < n + 2
      · simp only [hk, ↓reduceIte]
        have hk_le : k ≤ n := by omega
        have hk_lt : k < n + 1 := by omega
        simp only [hk_lt, ↓reduceIte]
        have hrec := aTwo_recurrence n k
        -- Multiply target identity by `(k + 1)! ≠ 0`
        have hfac_ne : (((k + 1).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        apply mul_left_cancel₀ hfac_ne
        have hch1 : ((k + 1).factorial : ℚ) * ((n + 1).choose (k + 1) : ℚ) *
            ((n + 1 - (k + 1)).factorial : ℚ) = ((n + 1).factorial : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk_le)
          have hQ : ((n + 1).choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) *
              ((n + 1 - (k + 1)).factorial : ℚ) = ((n + 1).factorial : ℚ) := by exact_mod_cast h
          linarith
        have hch2 : ((k + 1).factorial : ℚ) * (n.choose k : ℚ) * ((n - k).factorial : ℚ) =
            ((k + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial hk_le
          have hQ : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
              (n.factorial : ℚ) := by exact_mod_cast h
          rw [Nat.factorial_succ, Nat.cast_mul]
          calc ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * (n.choose k : ℚ) * ((n - k).factorial : ℚ)
              = ((k + 1 : ℕ) : ℚ) * ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
                ring
            _ = ((k + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by rw [hQ]
        split_ifs with hk1_lt
        · have hch3 : ((k + 1).factorial : ℚ) * (n.choose (k + 1) : ℚ) *
              ((n - (k + 1)).factorial : ℚ) = (n.factorial : ℚ) := by
            have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n by omega)
            have hQ : (n.choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) *
                ((n - (k + 1)).factorial : ℚ) = (n.factorial : ℚ) := by exact_mod_cast h
            linarith
          have hfac_n1 : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          calc ((k + 1).factorial : ℚ) *
                ((n.choose k : ℚ) * ((n - k).factorial : ℚ) * aTwo n k -
                  (n.choose (k + 1) : ℚ) * ((n - (k + 1)).factorial : ℚ) * aTwo n (k + 1) *
                    (2 * (n : ℚ)))
              = (((k + 1).factorial : ℚ) * (n.choose k : ℚ) * ((n - k).factorial : ℚ)) * aTwo n k -
                (((k + 1).factorial : ℚ) * (n.choose (k + 1) : ℚ) * ((n - (k + 1)).factorial : ℚ)) *
                  aTwo n (k + 1) * (2 * (n : ℚ)) := by ring
            _ = (((k + 1 : ℕ) : ℚ) * (n.factorial : ℚ)) * aTwo n k -
                (n.factorial : ℚ) * aTwo n (k + 1) * (2 * (n : ℚ)) := by rw [hch2, hch3]
            _ = (n.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) * aTwo n k -
                  (2 * (n : ℚ)) * aTwo n (k + 1)) := by ring
            _ = (n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * aTwo (n + 1) (k + 1)) := by
                rw [← hrec]; ring
            _ = ((n + 1).factorial : ℚ) * aTwo (n + 1) (k + 1) := by rw [hfac_n1]; ring
            _ = ((k + 1).factorial : ℚ) *
                  (((n + 1).choose (k + 1) : ℚ) * ((n + 1 - (k + 1)).factorial : ℚ) *
                    aTwo (n + 1) (k + 1)) := by rw [← hch1]; ring
        · -- Here `k = n`
          have hkn : k = n := by omega
          subst hkn
          simp [aTwo_self]
      · -- Here `k + 1 ≥ n + 2`
        have hk_not : ¬ k < n + 1 := by omega
        have hk1_not : ¬ k + 1 < n + 1 := by omega
        simp [hk, hk_not, hk1_not]

lemma isBinomNormalized_prod_X_sub_two_mul (n : ℕ) :
    IsBinomNormalized 2 n (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (2 * (i : ℚ)))) := by
  refine ⟨fun k => ⟨((n - k).factorial : ℚ) * aTwo n k,
    (pLocalSubring 2).mul_mem (natCast_mem (pLocalSubring 2) _) (aTwo_mem_twoLocal n k)⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp [aTwo_self]
  · rw [prod_X_sub_two_mul_eq_sum_aTwo]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    ring

/-- Obstructing polynomial for `p = 2` (ALL `d : ℕ`): there exists a monic binomially normalized
polynomial over `ℤ_(2)` vanishing at every `n ∈ range (2 * excessRadixSum 2 d)`. -/
theorem exists_localization_vanishing_binomPoly_two (d : ℕ) :
    ∃ c : ℕ → pLocalSubring 2, c d = 1 ∧
      ∀ n ∈ Finset.range (2 * excessRadixSum 2 d),
        (∑ k ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k).eval (n : ℚ) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ => 1, rfl, ?_⟩
    have hr0 : excessRadixSum 2 0 = 0 := (excessRadixSum_eq_zero_iff (by omega) 0).2 (by simp [digitSum])
    simp [hr0]
  · obtain ⟨hd_eq, hr_lt⟩ := excessRadixSum_two_eq hd
    set B := 2 ^ Nat.log 2 d
    set r := excessRadixSum 2 d
    let L_B : Polynomial ℚ := ∏ i ∈ Finset.range B, (Polynomial.X - Polynomial.C (2 * (i : ℚ)))
    let L_r : Polynomial ℚ := ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (2 * (i : ℚ)))
    let L_r_shift : Polynomial ℚ := L_r.comp (Polynomial.X + Polynomial.C ((-1 : pLocalSubring 2) : ℚ))
    have hLB : IsBinomNormalized 2 B L_B := isBinomNormalized_prod_X_sub_two_mul B
    have hLr : IsBinomNormalized 2 r L_r_shift :=
      (isBinomNormalized_prod_X_sub_two_mul r).comp_add_C (-1)
    have hcf : ¬ 2 ∣ (B + r).choose B := by
      rw [← hd_eq, ← Nat.choose_symm (by omega : B ≤ d)]
      have hsub : d - B = r := by omega
      rw [hsub]
      exact not_dvd_choose_excessRadixSum (p := 2) d
    have hprod : IsBinomNormalized 2 d (L_B * L_r_shift) := by
      rw [hd_eq]
      exact hLB.mul_of_not_dvd_choose hLr hcf
    rcases hprod with ⟨c, hcd, hF⟩
    refine ⟨c, hcd, fun n hn => ?_⟩
    rw [Finset.mem_range] at hn
    rw [← hF, Polynomial.eval_mul]
    rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    · -- Even `n = 2 * i`, `i < r < B`: `L_B.eval n = 0`
      have hiB : i < B := by omega
      have h0 : L_B.eval (n : ℚ) = 0 := by
        dsimp only [L_B]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_range.2 hiB) ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hni : (n : ℚ) = 2 * (i : ℚ) := by exact_mod_cast (by omega : n = 2 * i)
        linarith
      rw [h0, zero_mul]
    · -- Odd `n = 2 * i + 1`, `i < r`: `L_r_shift.eval n = L_r.eval (2 * i) = 0`
      have hir : i < r := by omega
      have h0 : L_r_shift.eval (n : ℚ) = 0 := by
        dsimp only [L_r_shift, L_r]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_range.2 hir) ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hni : (n : ℚ) + ((-1 : pLocalSubring 2) : ℚ) = 2 * (i : ℚ) := by
          have h1 : (n : ℚ) = 2 * (i : ℚ) + 1 := by exact_mod_cast (by omega : n = 2 * i + 1)
          have h2 : ((-1 : pLocalSubring 2) : ℚ) = -1 := by simp
          linarith
        linarith
      rw [h0, mul_zero]

/-! ## Section 4: General Obstructing Polynomial over `ℤ_(p)` for ALL Odd Primes `p` -/

/-! ### Section 4A: The odd-prime kernel `bOdd` and normalized step-`p` difference matrix -/

/-- Recursive `p`-local kernel `bOdd p j u = p ^ u * fwdDiffPow (j + u) j / (j + u)!`. -/
def bOdd (p : ℕ) : ℕ → ℕ → ℚ
  | 0, u => if u = 0 then 1 else 0
  | j + 1, u =>
    ∑ w ∈ Finset.range (u + 1), ((p : ℚ) ^ w / ((w + 1).factorial : ℚ)) * bOdd p j (u - w)

lemma bOdd_zero (p j : ℕ) : bOdd p j 0 = 1 := by
  induction j with
  | zero => simp [bOdd]
  | succ j ih => simp [bOdd, ih]

/-- For an odd prime `p` and `w ≥ 1`, `v_p((w + 1)!) + 1 ≤ w`. -/
private lemma multiplicity_factorial_succ_add_one_le {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    {w : ℕ} (hw : 1 ≤ w) :
    multiplicity p (w + 1).factorial + 1 ≤ w := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := w + 1) hp.out
  have hds_pos : 1 ≤ (Nat.digits p (w + 1)).sum := by
    rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
    have hdiv_or_mod : 0 < (w + 1) % p ∨ 0 < (w + 1) / p := by
      have hdm := Nat.div_add_mod (w + 1) p
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h1, h2⟩
      have h1' : (w + 1) % p = 0 := Nat.eq_zero_of_le_zero h1
      have h2' : (w + 1) / p = 0 := Nat.eq_zero_of_le_zero h2
      rw [h1', h2'] at hdm
      omega
    rcases hdiv_or_mod with hmod | hdiv
    · omega
    · have hlen : 0 < (Nat.digits p ((w + 1) / p)).sum := by
        have hsum := eq_sum_digits_pow (b := p) ((w + 1) / p)
        by_contra h0
        simp only [not_lt, Nat.le_zero] at h0
        have hzero : (w + 1) / p = 0 := by
          rw [hsum]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hsum_r : ∑ m ∈ Finset.range (Nat.digits p ((w + 1) / p)).length,
              (Nat.digits p ((w + 1) / p)).getD m 0 = 0 := by
            rw [← digitSum_eq_sum_range]; exact h0
          have hi0 := (Finset.sum_eq_zero_iff.1 hsum_r) i hi
          rw [hi0, zero_mul]
        omega
      omega
  have hmul_le : 2 * multiplicity p (w + 1).factorial ≤ w := by
    have h2 : 2 * multiplicity p (w + 1).factorial ≤ (p - 1) * multiplicity p (w + 1).factorial :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  omega

private lemma odd_pow_div_factorial_mem {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2) (w : ℕ) :
    (p : ℚ) ^ w / ((w + 1).factorial : ℚ) ∈ pLocalSubring p := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have hle := multiplicity_factorial_succ_add_one_le (p := p) hp_odd hw
    have hmult : multiplicity p (w + 1).factorial ≤ multiplicity p (p ^ w) := by
      rw [Nat.multiplicity_prime_pow]; omega
    simpa using nat_div_mem_pLocalSubring_of_multiplicity (p := p)
      (a := p ^ w) (b := (w + 1).factorial) (Nat.factorial_ne_zero _) hmult

private lemma modP_odd_pow_div_factorial_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    {w : ℕ} (hw : 1 ≤ w) :
    modP p ⟨(p : ℚ) ^ w / ((w + 1).factorial : ℚ), odd_pow_div_factorial_mem hp_odd w⟩ = 0 := by
  have hle := multiplicity_factorial_succ_add_one_le (p := p) hp_odd hw
  have hmult : multiplicity p (w + 1).factorial ≤ multiplicity p (p ^ (w - 1)) := by
    rw [Nat.multiplicity_prime_pow]; omega
  have hq_mem : (p : ℚ) ^ (w - 1) / ((w + 1).factorial : ℚ) ∈ pLocalSubring p := by
    simpa using nat_div_mem_pLocalSubring_of_multiplicity (p := p)
      (a := p ^ (w - 1)) (b := (w + 1).factorial) (Nat.factorial_ne_zero _) hmult
  have heq : (⟨(p : ℚ) ^ w / ((w + 1).factorial : ℚ), odd_pow_div_factorial_mem hp_odd w⟩ :
      pLocalSubring p) = ((p : ℕ) : pLocalSubring p) *
        ⟨(p : ℚ) ^ (w - 1) / ((w + 1).factorial : ℚ), hq_mem⟩ := by
    apply Subtype.ext
    change (p : ℚ) ^ w / ((w + 1).factorial : ℚ) =
      (p : ℚ) * ((p : ℚ) ^ (w - 1) / ((w + 1).factorial : ℚ))
    have hpow : (p : ℚ) ^ w = (p : ℚ) * (p : ℚ) ^ (w - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ']
    rw [hpow, mul_div_assoc]
  rw [heq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

lemma bOdd_mem_pLocalSubring {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (j u : ℕ) :
    bOdd p j u ∈ pLocalSubring p := by
  induction j generalizing u with
  | zero =>
    simp only [bOdd]
    split_ifs
    · exact (pLocalSubring p).one_mem
    · exact (pLocalSubring p).zero_mem
  | succ j ih =>
    simp only [bOdd]
    refine sum_mem fun w _ => ?_
    exact (pLocalSubring p).mul_mem (odd_pow_div_factorial_mem hp_odd w) (ih (u - w))

lemma modP_bOdd_eq_zero_of_pos {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (j : ℕ) {u : ℕ}
    (hu : 0 < u) :
    modP p ⟨bOdd p j u, bOdd_mem_pLocalSubring hp_odd j u⟩ = 0 := by
  induction j generalizing u with
  | zero =>
    have hne : u ≠ 0 := by omega
    have h0 : (⟨bOdd p 0 u, bOdd_mem_pLocalSubring hp_odd 0 u⟩ : pLocalSubring p) = 0 := by
      apply Subtype.ext; simp [bOdd, hne]
    rw [h0, map_zero]
  | succ j ih =>
    have hsum_sub : (⟨bOdd p (j + 1) u, bOdd_mem_pLocalSubring hp_odd (j + 1) u⟩ : pLocalSubring p) =
        ∑ w ∈ Finset.range (u + 1),
          ⟨(p : ℚ) ^ w / ((w + 1).factorial : ℚ), odd_pow_div_factorial_mem hp_odd w⟩ *
          ⟨bOdd p j (u - w), bOdd_mem_pLocalSubring hp_odd j (u - w)⟩ := by
      apply Subtype.ext
      simp [bOdd]
    rw [hsum_sub, map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_mul]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · rw [Nat.sub_zero, ih hu, mul_zero]
    · rw [modP_odd_pow_div_factorial_eq_zero hp_odd hw, zero_mul]

/-- Binomial identity for `fwdDiffPow`:
`fwdDiffPow l (j + 1) = ∑ w < l - j, l.choose (w + 1) * fwdDiffPow (l - 1 - w) j` for `j < l`. -/
private lemma fwdDiffPow_succ_eq_sum_choose {l j : ℕ} (hjl : j < l) :
    fwdDiffPow l (j + 1) =
      ∑ w ∈ Finset.range (l - j), (l.choose (w + 1) : ℤ) * fwdDiffPow (l - 1 - w) j := by
  -- First express `fwdDiffPow l (j + 1)` as `∑ i < l, l.choose i * fwdDiffPow i j`
  have h1 : fwdDiffPow l (j + 1) = ∑ i ∈ Finset.range l, (l.choose i : ℤ) * fwdDiffPow i j := by
    have hshift := fwdDiffPow_shift_eq l j
    have hdiff : fwdDiffPow l (j + 1) =
        ∑ t ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) *
          (((t : ℤ) + 1) ^ l - (t : ℤ) ^ l) := by
      have hexp : ∑ t ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) *
            (((t : ℤ) + 1) ^ l - (t : ℤ) ^ l) =
          (∑ t ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * ((t : ℤ) + 1) ^ l) -
          fwdDiffPow l j := by
        unfold fwdDiffPow
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith [hshift, hexp]
    rw [hdiff]
    have hbin : ∀ t : ℕ, ((t : ℤ) + 1) ^ l - (t : ℤ) ^ l =
        ∑ i ∈ Finset.range l, (l.choose i : ℤ) * (t : ℤ) ^ i := by
      intro t
      rw [add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc ∑ t ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) *
            (((t : ℤ) + 1) ^ l - (t : ℤ) ^ l)
        = ∑ t ∈ Finset.range (j + 1), ∑ i ∈ Finset.range l,
            (l.choose i : ℤ) * ((-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (t : ℤ) ^ i) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hbin t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.range l, (l.choose i : ℤ) * fwdDiffPow i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold fwdDiffPow
          rw [Finset.mul_sum]
  rw [h1]
  -- Drop terms `i < j` (where `fwdDiffPow i j = 0`), then reindex `w = l - 1 - i`
  have hsplit : ∑ i ∈ Finset.range l, (l.choose i : ℤ) * fwdDiffPow i j =
      ∑ i ∈ Finset.Ico j l, (l.choose i : ℤ) * fwdDiffPow i j := by
    have hsub : Finset.range l = Finset.range j ∪ Finset.Ico j l := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j l) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsub, Finset.sum_union hdisj]
    have hlow0 : ∑ i ∈ Finset.range j, (l.choose i : ℤ) * fwdDiffPow i j = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [fwdDiffPow_eq_zero_of_lt (Finset.mem_range.1 hi), mul_zero]
    rw [hlow0, zero_add]
  rw [hsplit]
  refine Finset.sum_bij (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro w hw
    simp only [Finset.mem_range] at hw
    exact ⟨l - 1 - w, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    have hsub1 : l - 1 - (l - 1 - i) = i := by omega
    have hsub2 : l - 1 - i + 1 = l - i := by omega
    rw [hsub1, hsub2, Nat.choose_symm (by omega : i ≤ l)]

/-- Exact closed form `bOdd p j u = p ^ u * fwdDiffPow (j + u) j / (j + u)!`. -/
lemma bOdd_eq_fwdDiffPow (p j u : ℕ) :
    bOdd p j u = (p : ℚ) ^ u * (fwdDiffPow (j + u) j : ℚ) / ((j + u).factorial : ℚ) := by
  induction j generalizing u with
  | zero =>
    cases u with
    | zero => simp [bOdd, fwdDiffPow]
    | succ u =>
      simp [bOdd, fwdDiffPow, zero_pow (Nat.succ_ne_zero u)]
  | succ j ih =>
    simp only [bOdd]
    have hfac_ne : (((j + 1 + u).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    apply mul_left_cancel₀ hfac_ne
    rw [mul_div_cancel₀ _ hfac_ne, Finset.mul_sum]
    have hterm : ∀ w ∈ Finset.range (u + 1),
        ((j + 1 + u).factorial : ℚ) *
          (((p : ℚ) ^ w / ((w + 1).factorial : ℚ)) * bOdd p j (u - w)) =
        (p : ℚ) ^ u * (((j + 1 + u).choose (w + 1) : ℚ) * (fwdDiffPow (j + (u - w)) j : ℚ)) := by
      intro w hw
      rw [Finset.mem_range] at hw
      rw [ih (u - w)]
      have hsub_eq : j + 1 + u - (w + 1) = j + (u - w) := by omega
      have hbi := Nat.choose_mul_factorial_mul_factorial (show w + 1 ≤ j + 1 + u by omega)
      rw [hsub_eq] at hbi
      have hbiQ : ((j + 1 + u).choose (w + 1) : ℚ) * ((w + 1).factorial : ℚ) *
          ((j + (u - w)).factorial : ℚ) = ((j + 1 + u).factorial : ℚ) := by exact_mod_cast hbi
      have hw1_ne : (((w + 1).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hju_ne : (((j + (u - w)).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hpow : (p : ℚ) ^ w * (p : ℚ) ^ (u - w) = (p : ℚ) ^ u := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [← hbiQ]
      field_simp
      rw [← hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hfwd := fwdDiffPow_succ_eq_sum_choose (l := j + 1 + u) (j := j) (by omega)
    have hlen : j + 1 + u - j = u + 1 := by omega
    rw [hlen] at hfwd
    have hfwdQ : (fwdDiffPow (j + 1 + u) (j + 1) : ℚ) =
        ∑ w ∈ Finset.range (u + 1),
          ((j + 1 + u).choose (w + 1) : ℚ) * (fwdDiffPow (j + 1 + u - 1 - w) j : ℚ) := by
      exact_mod_cast hfwd
    rw [hfwdQ]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_range] at hw
    have heq : j + 1 + u - 1 - w = j + (u - w) := by omega
    rw [heq]

/-- The `j`-th forward step-`p` difference of `F : ℚ[X]` evaluated at `a : ℚ`. -/
def fwdDiffStep (p j : ℕ) (F : Polynomial ℚ) (a : ℚ) : ℚ :=
  ∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) * F.eval (a + (p : ℚ) * (t : ℚ))

/-- Normalized difference-matrix entry `M_{(j, a), k} ∈ ℤ_(p)` for odd prime `p`. -/
def normDiffEntry (p d : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (j a k : ℕ) : pLocalSubring p :=
  if j ≤ k then
    ∑ u ∈ Finset.range (k - j + 1),
      ((((d - j).choose (k - j) * (k - j).descFactorial u : ℕ) : pLocalSubring p) *
        ((a : ℕ) : pLocalSubring p) ^ (k - j - u) *
        ⟨bOdd p j u, bOdd_mem_pLocalSubring hp_odd j u⟩)
  else 0

lemma modP_normDiffEntry {p d : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (j a k : ℕ) :
    modP p (normDiffEntry p d hp_odd j a k) =
      if j ≤ k then ((d - j).choose (k - j) : ZMod p) * (a : ZMod p) ^ (k - j) else 0 := by
  unfold normDiffEntry
  split_ifs with hjk
  · rw [map_sum, Finset.sum_eq_single 0]
    · simp only [Nat.descFactorial_zero, mul_one, Nat.sub_zero, map_mul, map_pow, map_natCast]
      have hb0 : (⟨bOdd p j 0, bOdd_mem_pLocalSubring hp_odd j 0⟩ : pLocalSubring p) = 1 := by
        apply Subtype.ext; exact bOdd_zero p j
      rw [hb0, map_one, mul_one]
    · intro u _ hu0
      rw [map_mul, modP_bOdd_eq_zero_of_pos hp_odd j (Nat.pos_of_ne_zero hu0), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
  · exact map_zero (modP p)

/-- Key combinatorial identity for the normalized difference matrix entries:
`d.choose k * k.choose (j + u) * (j + u)! = d.descFactorial j * ((d - j).choose (k - j) * (k - j).descFactorial u)`. -/
private lemma choose_mul_choose_mul_factorial_eq_descFactorial {d k j u : ℕ}
    (hju : j + u ≤ k) :
    d.choose k * k.choose (j + u) * (j + u).factorial =
      d.descFactorial j * ((d - j).choose (k - j) * (k - j).descFactorial u) := by
  have h1 : d.choose k * k.choose (j + u) = d.choose (j + u) * (d - (j + u)).choose (k - (j + u)) :=
    Nat.choose_mul hju
  have h2 : d.choose (j + u) * (j + u).factorial = d.descFactorial (j + u) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have h3 : (d - j).descFactorial u * d.descFactorial j = d.descFactorial (j + u) := by
    have := Nat.descFactorial_mul_descFactorial (n := d) (k := j) (m := j + u) (Nat.le_add_right j u)
    simpa [Nat.add_sub_cancel_left] using this
  have h4 : (d - j).descFactorial u * (d - j - u).choose (k - j - u) =
      (d - j).choose (k - j) * (k - j).descFactorial u := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have h5 := Nat.choose_mul (n := d - j) (k := k - j) (s := u) (by omega)
    calc u.factorial * (d - j).choose u * (d - j - u).choose (k - j - u)
        = u.factorial * ((d - j).choose u * (d - j - u).choose (k - j - u)) := by ring
      _ = u.factorial * ((d - j).choose (k - j) * (k - j).choose u) := by rw [← h5]
      _ = (d - j).choose (k - j) * (u.factorial * (k - j).choose u) := by ring
  have hsub1 : d - (j + u) = d - j - u := by omega
  have hsub2 : k - (j + u) = k - j - u := by omega
  calc d.choose k * k.choose (j + u) * (j + u).factorial
      = (d.choose (j + u) * (j + u).factorial) * (d - (j + u)).choose (k - (j + u)) := by
        rw [h1]; ring
    _ = d.descFactorial (j + u) * (d - j - u).choose (k - j - u) := by
        rw [h2, hsub1, hsub2]
    _ = d.descFactorial j * ((d - j).descFactorial u * (d - j - u).choose (k - j - u)) := by
        rw [← h3]; ring
    _ = d.descFactorial j * ((d - j).choose (k - j) * (k - j).descFactorial u) := by
        rw [h4]

/-- Exact factorization of `fwdDiffStep p j F a` via the normalized matrix `normDiffEntry`. -/
lemma fwdDiffStep_binomPoly_eq {p d : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (j a : ℕ) (c : ℕ → ℚ) :
    fwdDiffStep p j
        (∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * c k) * Polynomial.X ^ k)
        (a : ℚ) =
      (p : ℚ) ^ j * (d.descFactorial j : ℚ) *
        ∑ k ∈ Finset.range (d + 1), (normDiffEntry p d hp_odd j a k : ℚ) * c k := by
  unfold fwdDiffStep
  have heval : ∀ t : ℕ,
      (∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * c k) * Polynomial.X ^ k).eval
        ((a : ℚ) + (p : ℚ) * (t : ℚ)) =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℚ) * c k * ((a : ℚ) + (p : ℚ) * (t : ℚ)) ^ k := by
    intro t
    change Polynomial.evalRingHom ((a : ℚ) + (p : ℚ) * (t : ℚ)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  have h1 : ∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) *
        (∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * c k) * Polynomial.X ^ k).eval
          ((a : ℚ) + (p : ℚ) * (t : ℚ)) =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℚ) * c k *
        (∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) *
          ((a : ℚ) + (p : ℚ) * (t : ℚ)) ^ k) := by
    calc ∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) *
          (∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * c k) * Polynomial.X ^ k).eval
            ((a : ℚ) + (p : ℚ) * (t : ℚ))
        = ∑ t ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (d + 1),
            (d.choose k : ℚ) * c k *
              ((-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) * ((a : ℚ) + (p : ℚ) * (t : ℚ)) ^ k) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [heval t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℚ) * c k *
            (∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) *
              ((a : ℚ) + (p : ℚ) * (t : ℚ)) ^ k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  -- Expand the inner `t`-sum using the binomial theorem and `fwdDiffPow`
  have hinner : ∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) *
        ((a : ℚ) + (p : ℚ) * (t : ℚ)) ^ k =
      ∑ l ∈ Finset.range (k + 1), (k.choose l : ℚ) * (a : ℚ) ^ (k - l) * (p : ℚ) ^ l *
        (fwdDiffPow l j : ℚ) := by
    calc ∑ t ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) *
            ((a : ℚ) + (p : ℚ) * (t : ℚ)) ^ k
        = ∑ t ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℚ) * (a : ℚ) ^ (k - l) * (p : ℚ) ^ l *
              ((-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) * (t : ℚ) ^ l) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [add_comm (a : ℚ), add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [mul_pow]; ring
      _ = ∑ l ∈ Finset.range (k + 1), (k.choose l : ℚ) * (a : ℚ) ^ (k - l) * (p : ℚ) ^ l *
            (fwdDiffPow l j : ℚ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold fwdDiffPow
          push_cast
          rw [Finset.mul_sum]
  rw [hinner]
  unfold normDiffEntry
  split_ifs with hjk
  · -- `j ≤ k`: split `l ∈ range (k + 1)` at `j`, drop `l < j`, reindex `l = j + u`
    have hsplit : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℚ) * (a : ℚ) ^ (k - l) * (p : ℚ) ^ l *
          (fwdDiffPow l j : ℚ) =
        ∑ u ∈ Finset.range (k - j + 1), (k.choose (j + u) : ℚ) * (a : ℚ) ^ (k - j - u) *
          (p : ℚ) ^ (j + u) * (fwdDiffPow (j + u) j : ℚ) := by
      have hlen : k + 1 = j + (k - j + 1) := by omega
      conv_lhs => rw [hlen, Finset.sum_range_add]
      have hlow0 : ∑ l ∈ Finset.range j, (k.choose l : ℚ) * (a : ℚ) ^ (k - l) * (p : ℚ) ^ l *
            (fwdDiffPow l j : ℚ) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          rw [fwdDiffPow_eq_zero_of_lt (Finset.mem_range.1 hl), Int.cast_zero, mul_zero]
      rw [hlow0, zero_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsub : k - (j + u) = k - j - u := by omega
      rw [hsub]
    rw [hsplit]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    rw [bOdd_eq_fwdDiffPow p j u]
    have hbi := choose_mul_choose_mul_factorial_eq_descFactorial (d := d) (k := k) (j := j) (u := u)
      (by omega)
    have hbiQ : (d.choose k : ℚ) * (k.choose (j + u) : ℚ) * ((j + u).factorial : ℚ) =
        (d.descFactorial j : ℚ) * (((d - j).choose (k - j) : ℚ) * ((k - j).descFactorial u : ℚ)) := by
      exact_mod_cast hbi
    have hfac_ne : (((j + u).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [pow_add]
    field_simp
    linear_combination
      (p : ℚ) ^ j * (p : ℚ) ^ u * (a : ℚ) ^ (k - j - u) * (fwdDiffPow (j + u) j : ℚ) * c k * hbiQ
  · -- `k < j`: all terms have `l < j`, so `fwdDiffPow l j = 0`
    have h0 : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℚ) * (a : ℚ) ^ (k - l) * (p : ℚ) ^ l *
          (fwdDiffPow l j : ℚ) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_range] at hl
        rw [fwdDiffPow_eq_zero_of_lt (by omega), Int.cast_zero, mul_zero]
    rw [h0, mul_zero]
    simp

/-! ### Section 4B: `𝔽_p`-Linear Independence of Shifted Powers via Frobenius `X ^ P` & Unipotent Traces -/

private lemma pairwise_getD_le_of_le {L : List ℕ} (hL : L.Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < L.length) : L.getD i 0 ≤ L.getD j 0 := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    rw [List.pairwise_cons] at hL
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have hj' : j < t.length := by simpa using hj
        have hmem : t[j] ∈ t := List.getElem_mem hj'
        have hgetD : t.getD j 0 = t[j] := by simp [List.getD_eq_getElem?_getD, hj']
        rw [hgetD]
        exact hL.1 _ hmem
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getD_cons_succ]
        exact ih hL.2 (by omega) (by simpa using hj)

private lemma sublist_getD_le {A B : List ℕ} (hA : A.Pairwise (· ≤ ·)) (hsub : B.Sublist A) :
    ∀ i < B.length, A.getD i 0 ≤ B.getD i 0 := by
  induction hsub with
  | slnil => intro i hi; simp at hi
  | cons a h ih =>
    rename_i B' A'
    rw [List.pairwise_cons] at hA
    intro i hi
    cases i with
    | zero =>
      cases B' with
      | nil => simp at hi
      | cons b B'' =>
        simp only [List.getD_cons_zero]
        exact hA.1 b (h.subset List.mem_cons_self)
    | succ i =>
      simp only [List.getD_cons_succ]
      have hiA : i + 1 < A'.length := lt_of_lt_of_le hi h.length_le
      exact le_trans (pairwise_getD_le_of_le hA.2 (Nat.le_succ i) hiA) (ih hA.2 (i + 1) hi)
  | cons_cons a h ih =>
    rw [List.pairwise_cons] at hA
    intro i hi
    cases i with
    | zero => exact le_rfl
    | succ i =>
      simp only [List.getD_cons_succ]
      exact ih hA.2 i (by simpa using hi)

private lemma list_sum_eq_sum_range_getD (L : List ℕ) :
    L.sum = ∑ i ∈ Finset.range L.length, L.getD i 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih]
    omega

private lemma list_sublist_take_sum_le {A B : List ℕ} (hA : A.Pairwise (· ≤ ·))
    (hsub : B.Sublist A) {t : ℕ} (ht : t ≤ B.length) :
    (A.take t).sum ≤ B.sum := by
  have htA : t ≤ A.length := le_trans ht hsub.length_le
  rw [list_sum_eq_sum_range_getD (A.take t), list_sum_eq_sum_range_getD B,
    List.length_take, min_eq_left htA]
  calc ∑ i ∈ Finset.range t, (A.take t).getD i 0
      = ∑ i ∈ Finset.range t, A.getD i 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [List.getD_eq_getElem?_getD, hi, lt_of_lt_of_le hi htA]
    _ ≤ ∑ i ∈ Finset.range t, B.getD i 0 :=
        Finset.sum_le_sum fun i hi => sublist_getD_le hA hsub i (lt_of_lt_of_le (Finset.mem_range.1 hi) ht)
    _ ≤ ∑ i ∈ Finset.range B.length, B.getD i 0 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ht)

private lemma replicate_sublist_of_le {a b x : ℕ} (h : a ≤ b) :
    (List.replicate a x).Sublist (List.replicate b x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.replicate_succ]
    exact List.Sublist.cons x ih

private lemma flatMap_replicate_zipIdx_sublist {p : ℕ} :
    ∀ (L₁ L₂ : List ℕ) (s : ℕ), (∀ i, L₁.getD i 0 ≤ L₂.getD i 0) →
      ((L₁.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2)).Sublist
        ((L₂.zipIdx s).flatMap fun y => List.replicate y.1 (p ^ y.2))
  | [], _, _, _ => by simp
  | a :: t₁, [], s, h => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (by simpa using h 0)
    subst ha0
    simp only [List.zipIdx_cons, List.flatMap_cons, List.replicate_zero, List.nil_append,
      List.zipIdx_nil, List.flatMap_nil]
    exact flatMap_replicate_zipIdx_sublist t₁ [] (s + 1) (fun i => by simpa using h (i + 1))
  | a :: t₁, b :: t₂, s, h => by
    simp only [List.zipIdx_cons, List.flatMap_cons]
    have hab : a ≤ b := by simpa using h 0
    exact (replicate_sublist_of_le hab).append
      (flatMap_replicate_zipIdx_sublist t₁ t₂ (s + 1) (fun i => by simpa using h (i + 1)))

private lemma radixExpansionList_sublist_of_digits_le {p : ℕ} (hp : 2 ≤ p) {u n : ℕ}
    (hle : ∀ i, u / p ^ i % p ≤ n / p ^ i % p) :
    (radixExpansionList p u).Sublist (radixExpansionList p n) := by
  unfold radixExpansionList
  refine flatMap_replicate_zipIdx_sublist (Nat.digits p u) (Nat.digits p n) 0 fun i => ?_
  rw [digits_getD_eq_div_mod hp, digits_getD_eq_div_mod hp]
  exact hle i

private lemma radixExpansionList_add_units {p : ℕ} (hp : 2 ≤ p) {H i : ℕ}
    (hcarry : H % p + i < p) :
    radixExpansionList p (H + i) = List.replicate i 1 ++ radixExpansionList p H := by
  unfold radixExpansionList
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp only [zero_add, Nat.digits_zero, List.zipIdx_nil, List.flatMap_nil, List.append_nil]
      have hdig : Nat.digits p i = [i] := Nat.digits_of_lt p i (by omega) (by simpa using hcarry)
      simp [hdig]
  · have hHi : 0 < H + i := by omega
    have hmod : (H + i) % p = H % p + i := by
      have hdm := Nat.div_add_mod H p
      have heq : H + i = p * (H / p) + (H % p + i) := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hcarry]
    have hdiv : (H + i) / p = H / p := by
      have hdm := Nat.div_add_mod H p
      have heq : H + i = p * (H / p) + (H % p + i) := by omega
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcarry, add_zero]
    rw [Nat.digits_def' (by omega) hHi, Nat.digits_def' (by omega) hH, hmod, hdiv]
    simp only [List.zipIdx_cons, List.flatMap_cons, pow_zero]
    rw [add_comm (H % p) i, List.replicate_add, List.append_assoc]

/-- The trace polynomial `T_i(Y) = ∑ a : ZMod p, (Y + C a) ^ (H + i)`. -/
private noncomputable def tracePoly (p : ℕ) [Fact p.Prime] (H i : ℕ) : Polynomial (ZMod p) :=
  ∑ a : ZMod p, (Polynomial.X + Polynomial.C a) ^ (H + i)

/-- The exact degree of `T_i(Y)`: sum of the `i` largest entries of `radixExpansionList p H`. -/
private def traceDeg (p H i : ℕ) : ℕ :=
  ((radixExpansionList p H).drop (p - 1 - i)).sum

private lemma traceDeg_zero {p : ℕ} {H : ℕ} (hds : digitSum p H = p - 1) :
    traceDeg p H 0 = 0 := by
  unfold traceDeg
  have hlen : (radixExpansionList p H).length = p - 1 := by
    rw [radixExpansionList_length, hds]
  simp only [Nat.sub_zero]
  rw [List.drop_eq_nil_of_le (by omega)]
  simp

private lemma traceDeg_strictMono {p : ℕ} (hp : 2 ≤ p) {H : ℕ} (hds : digitSum p H = p - 1)
    {i₁ i₂ : ℕ} (hlt : i₁ < i₂) (hi₂ : i₂ ≤ p - 1) :
    traceDeg p H i₁ < traceDeg p H i₂ := by
  unfold traceDeg
  set L := radixExpansionList p H
  have hlen : L.length = p - 1 := by rw [radixExpansionList_length, hds]
  set a := p - 1 - i₂
  set b := p - 1 - i₁
  have hab : a < b := by omega
  have hb : b ≤ L.length := by omega
  have hsplit : L.drop a = (L.drop a).take (b - a) ++ L.drop b := by
    have h1 := (List.take_append_drop (b - a) (L.drop a)).symm
    rw [List.drop_drop, show a + (b - a) = b by omega] at h1
    exact h1
  rw [hsplit, List.sum_append]
  have hne : ((L.drop a).take (b - a)) ≠ [] := by
    intro hnil
    have hlen0 := congr_arg List.length hnil
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen0
    omega
  obtain ⟨x, xs, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hx_mem : x ∈ L := by
    have hx1 : x ∈ (L.drop a).take (b - a) := by rw [hcons]; exact List.mem_cons_self
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx1)
  have hx_pos : 1 ≤ x := radixExpansionList_mem_pos (by omega) H x hx_mem
  rw [hcons, List.sum_cons]
  omega

private lemma coeff_tracePoly {p : ℕ} [Fact p.Prime] (H i k : ℕ) :
    (tracePoly p H i).coeff k =
      if k ≤ H + i then
        (((H + i).choose k : ℕ) : ZMod p) * ∑ a : ZMod p, a ^ (H + i - k)
      else 0 := by
  unfold tracePoly
  change (Polynomial.lcoeff (ZMod p) k) _ = _
  rw [map_sum]
  have hterm : ∀ a : ZMod p,
      (Polynomial.lcoeff (ZMod p) k) ((Polynomial.X + Polynomial.C a) ^ (H + i)) =
        if k ≤ H + i then (((H + i).choose k : ℕ) : ZMod p) * a ^ (H + i - k) else 0 := by
    intro a
    rw [Polynomial.lcoeff_apply, add_pow]
    change (Polynomial.lcoeff (ZMod p) k) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, ← map_pow, ← map_natCast Polynomial.C]
    have hmul : ∀ m ∈ Finset.range (H + i + 1),
        (Polynomial.X ^ m * Polynomial.C (a ^ (H + i - m)) *
          Polynomial.C (((H + i).choose m : ℕ) : ZMod p)).coeff k =
        if k = m then (((H + i).choose m : ℕ) : ZMod p) * a ^ (H + i - m) else 0 := by
      intro m _
      have hrew : Polynomial.X ^ m * Polynomial.C (a ^ (H + i - m)) *
            Polynomial.C (((H + i).choose m : ℕ) : ZMod p) =
          Polynomial.C ((((H + i).choose m : ℕ) : ZMod p) * a ^ (H + i - m)) * Polynomial.X ^ m := by
        rw [map_mul]; ring
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    split_ifs with ha hb
    · rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  split_ifs with hk
  · rw [Finset.mul_sum]
  · simp

private lemma coeff_tracePoly_top_ne_zero {p : ℕ} [hp : Fact p.Prime] {H m i : ℕ}
    (hds : digitSum p H = p - 1) (hm : m + H % p ≤ p - 1) (hi : i ≤ m) :
    (tracePoly p H i).coeff (traceDeg p H i) ≠ 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hcarry : H % p + i < p := by omega
  have hlist : radixExpansionList p (H + i) = List.replicate i 1 ++ radixExpansionList p H :=
    radixExpansionList_add_units hp2 hcarry
  set L := radixExpansionList p (H + i)
  have hdrop : L.drop (p - 1) = (radixExpansionList p H).drop (p - 1 - i) := by
    rw [hlist, List.drop_append]
    have hi_le : i ≤ p - 1 := by omega
    simp [List.length_replicate, Nat.sub_eq_zero_of_le hi_le]
  set D := traceDeg p H i
  set u := (L.take (p - 1)).sum
  have hD_eq : D = (L.drop (p - 1)).sum := by unfold D traceDeg; rw [hdrop]
  have huD : u + D = H + i := by
    rw [hD_eq]
    dsimp only [u]
    rw [← List.sum_append, List.take_append_drop, radixExpansionList_sum]
  -- Show `u` and `D` add carry-free in base `p` and `digitSum p u = p - 1`
  let fR : ℕ → ℕ := fun pos =>
    min ((Nat.digits p (H + i)).getD pos 0)
      ((p - 1) - ∑ j ∈ Finset.range pos, (Nat.digits p (H + i)).getD j 0)
  let fS : ℕ → ℕ := fun pos => (Nat.digits p (H + i)).getD pos 0 - fR pos
  have hu_sum : u = ∑ pos ∈ Finset.range (Nat.digits p (H + i)).length, fR pos * p ^ pos := by
    dsimp only [u, L, radixExpansionList, fR]
    simpa using take_flatMap_replicate_zipIdx_sum (Nat.digits p (H + i)) p 0 (p - 1)
  have hD_sum : D = ∑ pos ∈ Finset.range (Nat.digits p (H + i)).length, fS pos * p ^ pos := by
    rw [hD_eq]
    dsimp only [L, radixExpansionList, fS, fR]
    simpa using drop_flatMap_replicate_zipIdx_sum (Nat.digits p (H + i)) p 0 (p - 1)
  have hfR_lt : ∀ pos < (Nat.digits p (H + i)).length, fR pos < p := fun pos _ =>
    lt_of_le_of_lt (min_le_left _ _) (digits_getD_lt_base hp2 (H + i) pos)
  have hfS_lt : ∀ pos < (Nat.digits p (H + i)).length, fS pos < p := fun pos _ =>
    lt_of_le_of_lt (Nat.sub_le _ _) (digits_getD_lt_base hp2 (H + i) pos)
  have hds_Hi : digitSum p (H + i) = (p - 1) + i := by
    have h1 : L.length = digitSum p (H + i) := radixExpansionList_length p (H + i)
    rw [hlist, List.length_append, List.length_replicate, radixExpansionList_length, hds] at h1
    omega
  have hds_u : digitSum p u = p - 1 := by
    rw [hu_sum, digitSum_of_sum_digits hp2 fR hfR_lt]
    dsimp only [fR]
    rw [sum_min_prefix_sub]
    have hsum : (Nat.digits p (H + i)).sum = digitSum p (H + i) := rfl
    rw [hsum, hds_Hi]
    omega
  have hnd_ch : ¬ p ∣ (H + i).choose D := by
    rw [not_dvd_choose_iff_digits_le]
    intro pos
    rw [hD_sum, sum_digits_div_pow_mod hp2 fS hfS_lt pos, ← digits_getD_eq_div_mod hp2]
    split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  have hu_pos : 0 < u := by
    by_contra hu0
    simp only [not_lt, Nat.le_zero] at hu0
    rw [hu0] at hds_u
    simp [digitSum] at hds_u
    omega
  have hu_dvd : (p - 1) ∣ u := by
    have hmod := modEq_digitSum hp2 u
    rw [hds_u] at hmod
    rw [Nat.dvd_iff_mod_eq_zero, hmod, Nat.mod_self]
  rw [coeff_tracePoly]
  have hD_le : D ≤ H + i := by omega
  have hsub : H + i - D = u := by omega
  simp only [hD_le, ↓reduceIte, hsub, zmod_sum_pow_eq, hu_pos, hu_dvd, and_self]
  intro h0
  have hch0 : (((H + i).choose D : ℕ) : ZMod p) = 0 := by
    simpa [mul_neg, mul_one] using h0
  exact hnd_ch ((ZMod.natCast_eq_zero_iff _ p).1 hch0)

private lemma coeff_tracePoly_eq_zero_of_gt {p : ℕ} [hp : Fact p.Prime] {H m i k : ℕ}
    (hm : m + H % p ≤ p - 1) (hi : i ≤ m)
    (hk : traceDeg p H i < k) :
    (tracePoly p H i).coeff k = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [coeff_tracePoly]
  split_ifs with hkle
  · by_contra hne
    have hch_ne : (((H + i).choose k : ℕ) : ZMod p) ≠ 0 := fun h0 => hne (by simp [h0])
    have hsum_ne : ∑ a : ZMod p, a ^ (H + i - k) ≠ 0 := fun h0 => hne (by simp [h0])
    rw [zmod_sum_pow_eq] at hsum_ne
    have hcond : 0 < H + i - k ∧ (p - 1) ∣ (H + i - k) := by
      by_contra hc
      rw [ite_eq_right_iff.2 (fun h => absurd h hc)] at hsum_ne
      exact hsum_ne rfl
    set u := H + i - k
    have hnd_u : ¬ p ∣ (H + i).choose u := by
      rw [show (H + i).choose u = (H + i).choose k from Nat.choose_symm hkle]
      intro hdvd
      exact hch_ne ((ZMod.natCast_eq_zero_iff _ p).2 hdvd)
    have hdig_le : ∀ pos, u / p ^ pos % p ≤ (H + i) / p ^ pos % p :=
      (not_dvd_choose_iff_digits_le (H + i) u).1 hnd_u
    have hsub : (radixExpansionList p u).Sublist (radixExpansionList p (H + i)) :=
      radixExpansionList_sublist_of_digits_le hp2 hdig_le
    -- Since `u > 0` and `(p - 1) ∣ u`, we have `p - 1 ≤ digitSum p u`
    have hds_u_ge : p - 1 ≤ (radixExpansionList p u).length := by
      rw [radixExpansionList_length]
      have hdvd_ds : (p - 1) ∣ digitSum p u := by
        have hmod := modEq_digitSum hp2 u
        rw [Nat.dvd_iff_mod_eq_zero, ← hmod]
        exact Nat.dvd_iff_mod_eq_zero.1 hcond.2
      have hds_pos : 0 < digitSum p u := by
        by_contra h0
        simp only [not_lt, Nat.le_zero] at h0
        have hu0 : u = 0 := by
          rw [eq_sum_digits_pow (b := p) u]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hsum_r : ∑ r ∈ Finset.range (Nat.digits p u).length, (Nat.digits p u).getD r 0 = 0 := by
            rw [← digitSum_eq_sum_range]; exact h0
          rw [(Finset.sum_eq_zero_iff.1 hsum_r) j hj, zero_mul]
        omega
      exact Nat.le_of_dvd hds_pos hdvd_ds
    have htake_le : ((radixExpansionList p (H + i)).take (p - 1)).sum ≤ u := by
      rw [← radixExpansionList_sum p u]
      exact list_sublist_take_sum_le (radixExpansionList_pairwise (by omega) (H + i)) hsub hds_u_ge
    -- Compare with `u_min + traceDeg p H i = H + i`
    have hlist : radixExpansionList p (H + i) = List.replicate i 1 ++ radixExpansionList p H :=
      radixExpansionList_add_units hp2 (by omega)
    have hdrop : (radixExpansionList p (H + i)).drop (p - 1) =
        (radixExpansionList p H).drop (p - 1 - i) := by
      rw [hlist, List.drop_append]
      have hi_le : i ≤ p - 1 := by omega
      simp [List.length_replicate, Nat.sub_eq_zero_of_le hi_le]
    have htot : ((radixExpansionList p (H + i)).take (p - 1)).sum + traceDeg p H i = H + i := by
      unfold traceDeg
      rw [← hdrop, ← List.sum_append, List.take_append_drop, radixExpansionList_sum]
    omega
  · rfl

/-- Linear independence of any family `{T_i : i ∈ I}` (`I ⊆ range (m + 1)`) by strictly increasing
degrees. -/
private lemma linearIndep_tracePoly {p : ℕ} [hp : Fact p.Prime] {H m : ℕ}
    (hds : digitSum p H = p - 1) (hm : m + H % p ≤ p - 1)
    {I : Finset ℕ} (hI : ∀ i ∈ I, i ≤ m) (α : ℕ → ZMod p)
    (hsum : ∑ i ∈ I, Polynomial.C (α i) * tracePoly p H i = 0) :
    ∀ i ∈ I, α i = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_contra hne
  push Not at hne
  let S := I.filter (fun i => α i ≠ 0)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi, hα⟩
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hα⟩⟩
  let i₀ := S.max' hSne
  have hi₀S : i₀ ∈ S := Finset.max'_mem S hSne
  have hi₀I : i₀ ∈ I := (Finset.mem_filter.1 hi₀S).1
  have hα₀ : α i₀ ≠ 0 := (Finset.mem_filter.1 hi₀S).2
  have hc := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (traceDeg p H i₀)) hsum
  change (Polynomial.lcoeff (ZMod p) (traceDeg p H i₀)) _ = 0 at hc
  rw [map_sum] at hc
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · exact mul_ne_zero hα₀ (coeff_tracePoly_top_ne_zero hds hm (hI i₀ hi₀I)) hc
  · intro i hi hine
    by_cases hαi : α i = 0
    · rw [hαi, zero_mul]
    · have hiS : i ∈ S := Finset.mem_filter.2 ⟨hi, hαi⟩
      have hle : i ≤ i₀ := Finset.le_max' S i hiS
      have hlt : i < i₀ := lt_of_le_of_ne hle hine
      have hdeg_lt : traceDeg p H i < traceDeg p H i₀ :=
        traceDeg_strictMono hp2 hds hlt (by have := hI i₀ hi₀I; omega)
      rw [coeff_tracePoly_eq_zero_of_gt hm (hI i hi) hdeg_lt, mul_zero]
  · intro hnot; exact absurd hi₀I hnot

/-- Linear independence of `{1} ∪ {T_i : i ∈ I}` when `∀ i ∈ I, 1 ≤ i ∧ i ≤ m`. -/
private lemma linearIndep_one_tracePoly {p : ℕ} [hp : Fact p.Prime] {H m : ℕ}
    (hds : digitSum p H = p - 1) (hm : m + H % p ≤ p - 1)
    {I : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ m) (μ : ZMod p) (α : ℕ → ZMod p)
    (hsum : Polynomial.C μ + ∑ i ∈ I, Polynomial.C (α i) * tracePoly p H i = 0) :
    μ = 0 ∧ ∀ i ∈ I, α i = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hα : ∀ i ∈ I, α i = 0 := by
    by_contra hne
    push Not at hne
    let S := I.filter (fun i => α i ≠ 0)
    have hSne : S.Nonempty := by
      rcases hne with ⟨i, hi, hα⟩
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hα⟩⟩
    let i₀ := S.max' hSne
    have hi₀S : i₀ ∈ S := Finset.max'_mem S hSne
    have hi₀I : i₀ ∈ I := (Finset.mem_filter.1 hi₀S).1
    have hα₀ : α i₀ ≠ 0 := (Finset.mem_filter.1 hi₀S).2
    have hdeg_pos : 0 < traceDeg p H i₀ := by
      rw [← traceDeg_zero hds]
      exact traceDeg_strictMono hp2 hds (hI i₀ hi₀I).1 (by have := (hI i₀ hi₀I).2; omega)
    have hc := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (traceDeg p H i₀)) hsum
    have hdeg_ne : traceDeg p H i₀ ≠ 0 := Nat.ne_of_gt hdeg_pos
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.2 (fun h => absurd h hdeg_ne),
      zero_add] at hc
    change (Polynomial.lcoeff (ZMod p) (traceDeg p H i₀)) _ = 0 at hc
    rw [map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · exact mul_ne_zero hα₀ (coeff_tracePoly_top_ne_zero hds hm (hI i₀ hi₀I).2) hc
    · intro i hi hine
      by_cases hαi : α i = 0
      · rw [hαi, zero_mul]
      · have hiS : i ∈ S := Finset.mem_filter.2 ⟨hi, hαi⟩
        have hle : i ≤ i₀ := Finset.le_max' S i hiS
        have hlt : i < i₀ := lt_of_le_of_ne hle hine
        have hdeg_lt : traceDeg p H i < traceDeg p H i₀ :=
          traceDeg_strictMono hp2 hds hlt (by have := (hI i₀ hi₀I).2; omega)
        rw [coeff_tracePoly_eq_zero_of_gt hm (hI i hi).2 hdeg_lt, mul_zero]
    · intro hnot; exact absurd hi₀I hnot
  refine ⟨?_, hα⟩
  have hsum0 : ∑ i ∈ I, Polynomial.C (α i) * tracePoly p H i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hα i hi, map_zero, zero_mul]
  rw [hsum0, add_zero] at hsum
  simpa using congr_arg (fun f : Polynomial (ZMod p) => f.coeff 0) hsum

/-- Translation difference operator `(shiftDiff f) i a = f i (a - 1) - f i a` on `ℕ → ZMod p → ZMod p`. -/
private def shiftDiff {p : ℕ} (f : ℕ → ZMod p → ZMod p) : ℕ → ZMod p → ZMod p :=
  fun i a => f i (a - 1) - f i a

private lemma shiftDiff_iterate {p : ℕ} (k : ℕ) (f : ℕ → ZMod p → ZMod p) (i : ℕ) (a : ZMod p) :
    (shiftDiff^[k] f) i a =
      ∑ t ∈ Finset.range (k + 1),
        ((-1 : ZMod p) ^ (k - t) * (k.choose t : ZMod p)) * f i (a - (t : ZMod p)) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftDiff, ih (a - 1), ih a]
    -- Expand RHS into `t = 0`, `1 ≤ t ≤ k`, and `t = k + 1`
    have hA : ∑ t ∈ Finset.range (k + 1),
        ((-1 : ZMod p) ^ (k - t) * (k.choose t : ZMod p)) * f i (a - 1 - (t : ZMod p)) =
        (∑ t ∈ Finset.range k,
          ((-1 : ZMod p) ^ (k - t) * (k.choose t : ZMod p)) * f i (a - ((t + 1 : ℕ) : ZMod p))) +
        f i (a - ((k + 1 : ℕ) : ZMod p)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_add]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 2
        ring
      · congr 1
        ring
    have hB : ∑ t ∈ Finset.range (k + 1),
        ((-1 : ZMod p) ^ (k - t) * (k.choose t : ZMod p)) * f i (a - (t : ZMod p)) =
        (∑ t ∈ Finset.range k,
          ((-1 : ZMod p) ^ (k - (t + 1)) * (k.choose (t + 1) : ZMod p)) *
            f i (a - ((t + 1 : ℕ) : ZMod p))) +
        (-1 : ZMod p) ^ k * f i a := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero]
    rw [hA, hB]
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero,
      Nat.succ_sub_succ_eq_sub, Nat.sub_self, pow_zero, Nat.choose_self, one_mul]
    have hmid : (∑ t ∈ Finset.range k,
          ((-1 : ZMod p) ^ (k - t) * (k.choose t : ZMod p)) * f i (a - ((t + 1 : ℕ) : ZMod p))) -
        (∑ t ∈ Finset.range k,
          ((-1 : ZMod p) ^ (k - (t + 1)) * (k.choose (t + 1) : ZMod p)) *
            f i (a - ((t + 1 : ℕ) : ZMod p))) =
        ∑ t ∈ Finset.range k,
          ((-1 : ZMod p) ^ (k - t) * ((k + 1).choose (t + 1) : ZMod p)) *
            f i (a - ((t + 1 : ℕ) : ZMod p)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      have hsub : k - t = (k - (t + 1)) + 1 := by omega
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, hsub, pow_succ]
      push_cast
      ring
    have hpow : (-1 : ZMod p) ^ (k + 1) = -((-1 : ZMod p) ^ k) := by rw [pow_succ]; ring
    rw [hpow]
    linear_combination hmid

private lemma shiftDiff_iterate_prime_eq_zero {p : ℕ} [hp : Fact p.Prime]
    (f : ℕ → ZMod p → ZMod p) :
    shiftDiff^[p] f = 0 := by
  ext i a
  rw [shiftDiff_iterate]
  have hp_pos : 0 < p := hp.out.pos
  have hlen : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
  rw [Finset.sum_range_succ]
  conv_lhs =>
    arg 1; arg 1
    rw [hlen]
  rw [Finset.sum_range_succ']
  have hmid0 : ∑ t ∈ Finset.range (p - 1),
      ((-1 : ZMod p) ^ (p - (t + 1)) * (p.choose (t + 1) : ZMod p)) *
        f i (a - ((t + 1 : ℕ) : ZMod p)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hdvd : p ∣ p.choose (t + 1) := by
      by_contra hnd
      have hle := (not_dvd_choose_iff_digits_le p (t + 1)).1 hnd 0
      simp only [pow_zero, Nat.div_one, Nat.mod_self] at hle
      rw [Nat.mod_eq_of_lt (by omega)] at hle
      omega
    have h0 : (p.choose (t + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
    rw [h0, mul_zero, zero_mul]
  rw [hmid0, zero_add]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, ZMod.natCast_self,
    sub_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.cast_zero, Pi.zero_apply]
  have hsign : (-1 : ZMod p) ^ p + 1 = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [neg_one_sq]
      change (1 : ZMod 2) + (1 : ZMod 2) = 0
      exact_mod_cast ZMod.natCast_self 2
    · have hodd : Odd p := hp.out.odd_of_ne_two hp2
      rw [Odd.neg_one_pow hodd]
      ring
  calc (-1 : ZMod p) ^ p * f i a + f i a = ((-1 : ZMod p) ^ p + 1) * f i a := by ring
    _ = 0 := by rw [hsign, zero_mul]

/-- The polynomial evaluation map `Φ_I(f) = ∑ i ∈ I, ∑ a : ZMod p, C (f i a) * (X + C a)^(H + i)`. -/
private noncomputable def orbitPoly {p : ℕ} [Fact p.Prime] (H : ℕ) (I : Finset ℕ)
    (f : ℕ → ZMod p → ZMod p) : Polynomial (ZMod p) :=
  ∑ i ∈ I, ∑ a : ZMod p, Polynomial.C (f i a) * (Polynomial.X + Polynomial.C a) ^ (H + i)

private lemma orbitPoly_shiftDiff {p : ℕ} [Fact p.Prime] (H : ℕ) (I : Finset ℕ)
    (f : ℕ → ZMod p → ZMod p) :
    orbitPoly H I (shiftDiff f) =
      (orbitPoly H I f).comp (Polynomial.X + Polynomial.C 1) - orbitPoly H I f := by
  unfold orbitPoly shiftDiff
  have hcomp : (∑ i ∈ I, ∑ a : ZMod p, Polynomial.C (f i a) * (Polynomial.X + Polynomial.C a) ^ (H + i)).comp
      (Polynomial.X + Polynomial.C 1) =
      ∑ i ∈ I, ∑ a : ZMod p, Polynomial.C (f i (a - 1)) * (Polynomial.X + Polynomial.C a) ^ (H + i) := by
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.sum_comp]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun b => ?_
    have hb : (Equiv.addRight (1 : ZMod p)) b = b + 1 := rfl
    rw [hb, add_sub_cancel_right]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.X_comp, map_add]
    ring
  rw [hcomp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sub, sub_mul]

private lemma orbitPoly_shiftDiff_iterate_eq_zero {p : ℕ} [Fact p.Prime] (H : ℕ) (I : Finset ℕ)
    (f : ℕ → ZMod p → ZMod p) {μ : ZMod p} (hconst : orbitPoly H I f = Polynomial.C μ)
    {k : ℕ} (hk : 1 ≤ k) :
    orbitPoly H I (shiftDiff^[k] f) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one]
    rw [orbitPoly_shiftDiff, hconst, Polynomial.C_comp, sub_self]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, Function.iterate_succ_apply', orbitPoly_shiftDiff,
      ih, Polynomial.zero_comp, sub_zero]

/-- If `shiftDiff g = 0` on `I`, then `g i a = g i 0` for all `i ∈ I, a : ZMod p`, so
`orbitPoly H I g = ∑ i ∈ I, C (g i 0) * tracePoly p H i`. -/
private lemma orbitPoly_eq_tracePoly_of_shiftDiff_zero {p : ℕ} [hp : Fact p.Prime] (H : ℕ)
    (I : Finset ℕ) (g : ℕ → ZMod p → ZMod p)
    (hinv : ∀ i ∈ I, ∀ a : ZMod p, shiftDiff g i a = 0) :
    (∀ i ∈ I, ∀ a : ZMod p, g i a = g i 0) ∧
      orbitPoly H I g = ∑ i ∈ I, Polynomial.C (g i 0) * tracePoly p H i := by
  have hconst : ∀ i ∈ I, ∀ a : ZMod p, g i a = g i 0 := by
    intro i hi a
    have hstep : ∀ n : ℕ, g i (n : ZMod p) = g i 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h0 := hinv i hi ((n + 1 : ℕ) : ZMod p)
        unfold shiftDiff at h0
        have hsub : ((n + 1 : ℕ) : ZMod p) - 1 = (n : ZMod p) := by push_cast; ring
        rw [hsub] at h0
        have heq : g i ((n + 1 : ℕ) : ZMod p) = g i (n : ZMod p) := (sub_eq_zero.1 h0).symm
        rw [heq, ih]
    have : NeZero p := ⟨hp.out.ne_zero⟩
    simpa [ZMod.natCast_zmod_val] using hstep a.val
  refine ⟨hconst, ?_⟩
  unfold orbitPoly tracePoly
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hconst i hi a]

/-- Unipotent orbit linear independence (Version 1, without `1`):
if `I ⊆ range (m + 1)` and `orbitPoly H I f = 0`, then `f = 0` on `I`. -/
private lemma orbitPoly_eq_zero_imp {p : ℕ} [hp : Fact p.Prime] {H m : ℕ}
    (hds : digitSum p H = p - 1) (hm : m + H % p ≤ p - 1)
    {I : Finset ℕ} (hI : ∀ i ∈ I, i ≤ m) (f : ℕ → ZMod p → ZMod p)
    (h0 : orbitPoly H I f = 0) :
    ∀ i ∈ I, ∀ a : ZMod p, f i a = 0 := by
  by_contra hne
  push Not at hne
  let S := (Finset.range p).filter (fun k => ∃ i ∈ I, ∃ a : ZMod p, (shiftDiff^[k] f) i a ≠ 0)
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.out.pos, by simpa using hne⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let k₀ := S.max' hSne
  have hk₀S : k₀ ∈ S := Finset.max'_mem S hSne
  have hk₀_lt : k₀ < p := Finset.mem_range.1 (Finset.mem_filter.1 hk₀S).1
  have hk₀_ne : ∃ i ∈ I, ∃ a : ZMod p, (shiftDiff^[k₀] f) i a ≠ 0 := (Finset.mem_filter.1 hk₀S).2
  set g := shiftDiff^[k₀] f
  have hg_inv : ∀ i ∈ I, ∀ a : ZMod p, shiftDiff g i a = 0 := by
    intro i hi a
    by_contra hne'
    have hsucc : (shiftDiff^[k₀ + 1] f) i a ≠ 0 := by
      rwa [Function.iterate_succ_apply']
    by_cases hlt : k₀ + 1 < p
    · have hmem : k₀ + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, ⟨i, hi, a, hsucc⟩⟩
      have hle : k₀ + 1 ≤ k₀ := Finset.le_max' S (k₀ + 1) hmem
      omega
    · have heq : k₀ + 1 = p := by omega
      rw [heq, shiftDiff_iterate_prime_eq_zero] at hsucc
      exact hsucc rfl
  have hg_poly0 : orbitPoly H I g = 0 := by
    rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
    · simpa [g, hk0] using h0
    · exact orbitPoly_shiftDiff_iterate_eq_zero H I f (μ := 0) (by rw [map_zero]; exact h0) hkpos
  obtain ⟨hg_const, hg_trace⟩ := orbitPoly_eq_tracePoly_of_shiftDiff_zero H I g hg_inv
  rw [hg_trace] at hg_poly0
  have hzero := linearIndep_tracePoly hds hm hI (fun i => g i 0) hg_poly0
  rcases hk₀_ne with ⟨i, hi, a, hga⟩
  exact hga (by rw [hg_const i hi a, hzero i hi])

/-- Unipotent orbit linear independence (Version 2, WITH `1`):
if `∀ i ∈ I, 1 ≤ i ∧ i ≤ m` and `C μ + orbitPoly H I f = 0`, then `μ = 0` and `f = 0` on `I`. -/
private lemma orbitPoly_add_C_eq_zero_imp {p : ℕ} [hp : Fact p.Prime] {H m : ℕ}
    (hds : digitSum p H = p - 1) (hm : m + H % p ≤ p - 1)
    {I : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ m) (μ : ZMod p) (f : ℕ → ZMod p → ZMod p)
    (h0 : Polynomial.C μ + orbitPoly H I f = 0) :
    μ = 0 ∧ ∀ i ∈ I, ∀ a : ZMod p, f i a = 0 := by
  have hconst : orbitPoly H I f = Polynomial.C (-μ) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right h0
  have hf0 : ∀ i ∈ I, ∀ a : ZMod p, f i a = 0 := by
    by_contra hne
    push Not at hne
    let S := (Finset.range p).filter (fun k => ∃ i ∈ I, ∃ a : ZMod p, (shiftDiff^[k] f) i a ≠ 0)
    have h0S : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hp.out.pos, by simpa using hne⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let k₀ := S.max' hSne
    have hk₀S : k₀ ∈ S := Finset.max'_mem S hSne
    have hk₀_lt : k₀ < p := Finset.mem_range.1 (Finset.mem_filter.1 hk₀S).1
    have hk₀_ne : ∃ i ∈ I, ∃ a : ZMod p, (shiftDiff^[k₀] f) i a ≠ 0 := (Finset.mem_filter.1 hk₀S).2
    set g := shiftDiff^[k₀] f
    have hg_inv : ∀ i ∈ I, ∀ a : ZMod p, shiftDiff g i a = 0 := by
      intro i hi a
      by_contra hne'
      have hsucc : (shiftDiff^[k₀ + 1] f) i a ≠ 0 := by
        rwa [Function.iterate_succ_apply']
      by_cases hlt : k₀ + 1 < p
      · have hmem : k₀ + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, ⟨i, hi, a, hsucc⟩⟩
        have hle : k₀ + 1 ≤ k₀ := Finset.le_max' S (k₀ + 1) hmem
        omega
      · have heq : k₀ + 1 = p := by omega
        rw [heq, shiftDiff_iterate_prime_eq_zero] at hsucc
        exact hsucc rfl
    obtain ⟨hg_const, hg_trace⟩ := orbitPoly_eq_tracePoly_of_shiftDiff_zero H I g hg_inv
    have hzero : ∀ i ∈ I, g i 0 = 0 := by
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
      · have h1 : Polynomial.C μ + ∑ i ∈ I, Polynomial.C (g i 0) * tracePoly p H i = 0 := by
          rw [← hg_trace]
          simpa [g, hk0] using h0
        exact (linearIndep_one_tracePoly hds hm hI μ (fun i => g i 0) h1).2
      · have h1 : ∑ i ∈ I, Polynomial.C (g i 0) * tracePoly p H i = 0 := by
          rw [← hg_trace]
          exact orbitPoly_shiftDiff_iterate_eq_zero H I f hconst hkpos
        exact linearIndep_tracePoly hds hm (fun i hi => (hI i hi).2) (fun i => g i 0) h1
    rcases hk₀_ne with ⟨i, hi, a, hga⟩
    exact hga (by rw [hg_const i hi a, hzero i hi])
  refine ⟨?_, hf0⟩
  have horb0 : orbitPoly H I f = 0 := by
    unfold orbitPoly
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun a _ => ?_
    rw [hf0 i hi a, map_zero, zero_mul]
  rw [horb0, add_zero] at h0
  simpa using congr_arg (fun f : Polynomial (ZMod p) => f.coeff 0) h0

/-- Extracting the `(k * P + q)`-th coefficient of `g(X ^ P) * X ^ l` when `q < P` and `l < P`. -/
private lemma coeff_comp_X_pow_mul_X_pow {R : Type*} [CommRing R] (g : Polynomial R)
    {P q l : ℕ} (hq : q < P) (hl : l < P) (k : ℕ) :
    (g.comp (Polynomial.X ^ P) * Polynomial.X ^ l).coeff (k * P + q) =
      if l = q then g.coeff k else 0 := by
  have hg : g = ∑ u ∈ g.support, Polynomial.C (g.coeff u) * Polynomial.X ^ u :=
    Polynomial.as_sum_support_C_mul_X_pow g
  conv_lhs => rw [hg]
  rw [Polynomial.sum_comp, Finset.sum_mul]
  change (Polynomial.lcoeff R (k * P + q)) _ = _
  rw [map_sum]
  have hterm : ∀ u ∈ g.support,
      (Polynomial.lcoeff R (k * P + q))
        ((Polynomial.C (g.coeff u) * Polynomial.X ^ u).comp (Polynomial.X ^ P) * Polynomial.X ^ l) =
      if u = k ∧ l = q then g.coeff u else 0 := by
    intro u _
    rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, ← pow_mul, mul_assoc, ← pow_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    have hiff : k * P + q = P * u + l ↔ u = k ∧ l = q := by
      constructor
      · intro heq
        have h1 : (k * P + q) % P = (u * P + l) % P := by rw [heq, mul_comm P u]
        have hP : 0 < P := by omega
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hl] at h1
        have hlq : l = q := h1.symm
        subst hlq
        have hmul : k * P = u * P := by linarith
        exact ⟨(Nat.mul_right_cancel hP hmul).symm, rfl⟩
      · rintro ⟨rfl, rfl⟩; ring
    simp only [hiff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hlq
  · subst hlq
    simp only [and_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (Polynomial.notMem_support_iff.1 hk).symm
  · refine Finset.sum_eq_zero fun u _ => ?_
    simp [hlq]

/-- Frobenius identity `(X + C a) ^ (p ^ e) = X ^ (p ^ e) + C a` in `(ZMod p)[X]`. -/
private lemma X_add_C_pow_prime_pow {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) (e : ℕ) :
    (Polynomial.X + Polynomial.C a) ^ (p ^ e) = Polynomial.X ^ (p ^ e) + Polynomial.C a := by
  rw [add_pow_char_pow, ← map_pow]
  congr 2
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- Full `𝔽_p`-linear independence of `{1} ∪ {(X + C a) ^ (s + t) : 1 ≤ t ≤ r, a : ZMod p}`
when `r = excessRadixSum p d > 0`. -/
private lemma shifted_powers_linearIndep {p d : ℕ} [hp : Fact p.Prime]
    (hr : 0 < excessRadixSum p d) (μ : ZMod p) (c : ℕ → ZMod p → ZMod p)
    (h0 : Polynomial.C μ +
        ∑ t ∈ Finset.Icc 1 (excessRadixSum p d),
          ∑ a : ZMod p, Polynomial.C (c t a) * (Polynomial.X + Polynomial.C a) ^ ((d - excessRadixSum p d) + t) = 0) :
    μ = 0 ∧ ∀ t ∈ Finset.Icc 1 (excessRadixSum p d), ∀ a : ZMod p, c t a = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set r := excessRadixSum p d
  set s := d - r
  obtain ⟨e, hP_dvd_s, hds_H, hm_add, _⟩ := excessRadixSum_cutoff_structure hp2 hr
  set P := p ^ e
  set H := s / P
  set m := r / P
  have hP_pos : 0 < P := Nat.pow_pos hp.out.pos
  have hs_eq : s = H * P := by
    have := Nat.div_mul_cancel hP_dvd_s
    exact this.symm
  -- Rewrite the `t ∈ Icc 1 r` sum grouped by `q = t % P ∈ range P` and `i = t / P ∈ I_q`
  let Iq : ℕ → Finset ℕ := fun q => (Finset.range (m + 1)).filter (fun i => 1 ≤ i * P + q ∧ i * P + q ≤ r)
  have hsum_regroup : ∀ (F : ℕ → Polynomial (ZMod p)),
      ∑ t ∈ Finset.Icc 1 r, F t =
        ∑ q ∈ Finset.range P, ∑ i ∈ Iq q, F (i * P + q) := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range P) (g := fun t => t % P)
      (fun t _ => Finset.mem_range.2 (Nat.mod_lt t hP_pos))]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hq
    refine Finset.sum_bij (fun t _ => t / P) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      simp only [Iq, Finset.mem_filter, Finset.mem_range]
      have hdm : t / P * P + q = t := by
        rw [← ht.2, mul_comm]; exact Nat.div_add_mod t P
      have hdiv_le : t / P ≤ m := Nat.div_le_div_right ht.1.2
      exact ⟨by omega, by omega, by omega⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_filter] at ht₁ ht₂
      have h1 := Nat.div_add_mod t₁ P
      have h2 := Nat.div_add_mod t₂ P
      rw [← h1, ← h2, heq, ht₁.2, ht₂.2]
    · intro i hi
      simp only [Iq, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i * P + q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hi.2, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]⟩
      · rw [mul_comm i P, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hq, add_zero]
    · intro t ht
      simp only [Finset.mem_filter] at ht
      have hdm : t / P * P + q = t := by
        rw [← ht.2, mul_comm]; exact Nat.div_add_mod t P
      rw [hdm]
  -- Helper: extract `(k * P + q)`-th coefficient of `C v * (X + C a) ^ (s + (i * P + q'))` when `q' ≤ q < P`
  have hcoeff_single : ∀ (v a : ZMod p) (i q q' k : ℕ), q < P → q' ≤ q →
      (Polynomial.C v * (Polynomial.X + Polynomial.C a) ^ (s + (i * P + q'))).coeff (k * P + q) =
        if q' = q then (Polynomial.C v * (Polynomial.X + Polynomial.C a) ^ (H + i)).coeff k else 0 := by
    intro v a i q q' k hq_lt hq'_le
    have hexp : s + (i * P + q') = P * (H + i) + q' := by rw [hs_eq]; ring
    rw [hexp, pow_add, pow_mul, X_add_C_pow_prime_pow]
    have hcomp : Polynomial.C v *
        ((Polynomial.X ^ P + Polynomial.C a) ^ (H + i) * (Polynomial.X + Polynomial.C a) ^ q') =
        ∑ l ∈ Finset.range (q' + 1),
          ((Polynomial.C (v * ((q'.choose l : ℕ) : ZMod p) * a ^ (q' - l)) *
              (Polynomial.X + Polynomial.C a) ^ (H + i)).comp (Polynomial.X ^ P) *
            Polynomial.X ^ l) := by
      conv_lhs =>
        arg 2; arg 2
        rw [add_pow]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, ← map_pow, ← map_natCast Polynomial.C]
      simp only [map_mul]
      ring
    rw [hcomp]
    change (Polynomial.lcoeff (ZMod p) (k * P + q)) _ = _
    rw [map_sum]
    split_ifs with hqq'
    · subst hqq'
      rw [Finset.sum_eq_single q']
      · simp only [Polynomial.lcoeff_apply, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.sub_self, pow_zero]
        rw [coeff_comp_X_pow_mul_X_pow _ hq_lt hq_lt k, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      · intro l hl hlne
        rw [Finset.mem_range] at hl
        simp only [Polynomial.lcoeff_apply]
        rw [coeff_comp_X_pow_mul_X_pow _ hq_lt (by omega) k, ite_eq_right_iff.2 (fun h => absurd h hlne)]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
    · refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_range] at hl
      simp only [Polynomial.lcoeff_apply]
      rw [coeff_comp_X_pow_mul_X_pow _ hq_lt (by omega) k,
        ite_eq_right_iff.2 (fun h => by omega)]
  -- Prove by descending induction on `q` (`q = P - 1, …, 0`) that all `c (i * P + q) a = 0` for `q > 0`
  have hvanish_pos : ∀ dstep : ℕ, dstep < P →
      ∀ q, P - 1 - dstep ≤ q → q < P → 0 < q →
        ∀ i ∈ Iq q, ∀ a : ZMod p, c (i * P + q) a = 0 := by
    intro dstep
    induction dstep with
    | zero =>
      intro hdstep q hq_ge hq_lt hq_pos
      have hq_eq : q = P - 1 := by omega
      subst hq_eq
      have horb0 : orbitPoly H (Iq (P - 1)) (fun i a => c (i * P + (P - 1)) a) = 0 := by
        ext k
        rw [Polynomial.coeff_zero]
        have hc := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (k * P + (P - 1))) h0
        have hne0 : k * P + (P - 1) ≠ 0 := by omega
        rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
          ite_eq_right_iff.2 (fun h => absurd h hne0), zero_add, hsum_regroup] at hc
        change (Polynomial.lcoeff (ZMod p) (k * P + (P - 1))) _ = 0 at hc
        rw [map_sum] at hc
        rw [Finset.sum_eq_single (P - 1)] at hc
        · unfold orbitPoly
          change (Polynomial.lcoeff (ZMod p) k) _ = 0
          rw [map_sum]
          rw [map_sum] at hc
          rw [← hc]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Polynomial.lcoeff_apply]
          simpa using (hcoeff_single (c (i * P + (P - 1)) a) a i (P - 1) (P - 1) k hq_lt le_rfl).symm
        · intro q' hq' hq'ne
          rw [Finset.mem_range] at hq'
          rw [map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_eq_zero fun a _ => ?_
          simp only [Polynomial.lcoeff_apply]
          rw [hcoeff_single (c (i * P + q') a) a i (P - 1) q' k hq_lt (by omega),
            ite_eq_right_iff.2 (fun h => absurd h hq'ne)]
        · intro hnot; exact absurd (Finset.mem_range.2 hq_lt) hnot
      exact orbitPoly_eq_zero_imp hds_H hm_add
        (fun i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
        (fun i a => c (i * P + (P - 1)) a) horb0
    | succ dstep ih =>
      intro hdstep q hq_ge hq_lt hq_pos
      by_cases hgt : P - 1 - dstep ≤ q
      · exact ih (by omega) q hgt hq_lt hq_pos
      · have hq_eq : q = P - 1 - (dstep + 1) := by omega
        have horb0 : orbitPoly H (Iq q) (fun i a => c (i * P + q) a) = 0 := by
          ext k
          rw [Polynomial.coeff_zero]
          have hc := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (k * P + q)) h0
          have hne0 : k * P + q ≠ 0 := by omega
          rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
            ite_eq_right_iff.2 (fun h => absurd h hne0), zero_add, hsum_regroup] at hc
          change (Polynomial.lcoeff (ZMod p) (k * P + q)) _ = 0 at hc
          rw [map_sum] at hc
          rw [Finset.sum_eq_single q] at hc
          · unfold orbitPoly
            change (Polynomial.lcoeff (ZMod p) k) _ = 0
            rw [map_sum]
            rw [map_sum] at hc
            rw [← hc]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Polynomial.lcoeff_apply]
            simpa using (hcoeff_single (c (i * P + q) a) a i q q k hq_lt le_rfl).symm
          · intro q' hq' hq'ne
            rw [Finset.mem_range] at hq'
            rcases lt_or_gt_of_ne hq'ne with hlt' | hgt'
            · rw [map_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [map_sum]
              refine Finset.sum_eq_zero fun a _ => ?_
              simp only [Polynomial.lcoeff_apply]
              rw [hcoeff_single (c (i * P + q') a) a i q q' k hq_lt (le_of_lt hlt'),
                ite_eq_right_iff.2 (fun h => absurd h hq'ne)]
            · rw [map_sum]
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [map_sum]
              refine Finset.sum_eq_zero fun a _ => ?_
              rw [ih (by omega) q' (by omega) hq' (by omega) i hi a, map_zero, zero_mul, map_zero]
          · intro hnot; exact absurd (Finset.mem_range.2 hq_lt) hnot
        exact orbitPoly_eq_zero_imp hds_H hm_add
          (fun i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
          (fun i a => c (i * P + q) a) horb0
  -- All positive remainders `q > 0` vanish!
  have hall_pos : ∀ q, 0 < q → q < P → ∀ i ∈ Iq q, ∀ a : ZMod p, c (i * P + q) a = 0 :=
    fun q hq_pos hq_lt => hvanish_pos (P - 1) (by omega) q (by omega) hq_lt hq_pos
  -- Now handle `q = 0` WITH `C μ`!
  have hq0_eq : Polynomial.C μ + orbitPoly H (Iq 0) (fun i a => c (i * P) a) = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    have hc := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (k * P + 0)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, hsum_regroup] at hc
    have hC_eq : (Polynomial.C μ).coeff (k * P + 0) = (Polynomial.C μ).coeff k := by
      simp only [add_zero, Polynomial.coeff_C]
      have hiff : k * P = 0 ↔ k = 0 := by
        constructor
        · intro h; exact (mul_eq_zero.1 h).resolve_right (Nat.ne_of_gt hP_pos)
        · intro h; simp [h]
      simp only [hiff]
    rw [hC_eq] at hc
    rw [Polynomial.coeff_add, ← hc]
    congr 1
    unfold orbitPoly
    change (Polynomial.lcoeff (ZMod p) k) _ = (Polynomial.lcoeff (ZMod p) (k * P + 0)) _
    rw [map_sum, map_sum]
    symm
    rw [Finset.sum_eq_single 0]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Polynomial.lcoeff_apply, add_zero]
      simpa using hcoeff_single (c (i * P) a) a i 0 0 k hP_pos le_rfl
    · intro q' hq' hq'ne
      rw [Finset.mem_range] at hq'
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hall_pos q' (Nat.pos_of_ne_zero hq'ne) hq' i hi a, map_zero, zero_mul, map_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 hP_pos) hnot
  have hI0 : ∀ i ∈ Iq 0, 1 ≤ i ∧ i ≤ m := by
    intro i hi
    simp only [Iq, Finset.mem_filter, Finset.mem_range, add_zero] at hi
    refine ⟨?_, by omega⟩
    by_contra hi0
    have : i = 0 := by omega
    subst this
    omega
  obtain ⟨hμ0, hq0_zero⟩ := orbitPoly_add_C_eq_zero_imp hds_H hm_add hI0 μ (fun i a => c (i * P) a) hq0_eq
  refine ⟨hμ0, fun t ht a => ?_⟩
  rw [Finset.mem_Icc] at ht
  set q := t % P
  set i := t / P
  have hq_lt : q < P := Nat.mod_lt t hP_pos
  have ht_eq : i * P + q = t := by
    dsimp only [i, q]; rw [mul_comm]; exact Nat.div_add_mod t P
  have hi_mem : i ∈ Iq q := by
    simp only [Iq, Finset.mem_filter, Finset.mem_range]
    have hi_le : i ≤ m := Nat.div_le_div_right ht.2
    exact ⟨by omega, by omega, by omega⟩
  rw [← ht_eq]
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · rw [hq0, add_zero]
    exact hq0_zero i (hq0 ▸ hi_mem) a
  · exact hall_pos q hqpos hq_lt i hi_mem a

/-! ### Section 4C: Full-Rank Minor Extraction, `ℤ_(p)` Lift, & Odd-Prime Obstructing Polynomial -/

/-- Row-independence of the reduced normalized difference matrix `Mbar` over `ZMod p`. -/
private lemma reduced_normDiffMatrix_rows_indep {p d : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hr : 0 < excessRadixSum p d)
    (w : Fin (excessRadixSum p d) × Fin p → ZMod p)
    (hw : ∀ k : Fin d,
      ∑ ja : Fin (excessRadixSum p d) × Fin p,
        w ja * modP p (normDiffEntry p d hp_odd ja.1.1 ja.2.1 k.1) = 0) :
    w = 0 := by
  let r := excessRadixSum p d
  let s := d - r
  have hr_le : r ≤ d := excessRadixSum_le p d
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let toFinP : ZMod p → Fin p := fun a => ⟨a.val, ZMod.val_lt a⟩
  let c : ℕ → ZMod p → ZMod p := fun t a =>
    if ht : 1 ≤ t ∧ t ≤ r then w (⟨r - t, by omega⟩, toFinP a) else 0
  let Ppoly : Polynomial (ZMod p) :=
    ∑ t ∈ Finset.Icc 1 r, ∑ a : ZMod p, Polynomial.C (c t a) * (Polynomial.X + Polynomial.C a) ^ (s + t)
  have hcoeff_pos : ∀ l : ℕ, 1 ≤ l → Ppoly.coeff l = 0 := by
    intro l hl
    by_cases hld : l ≤ d
    · set k : Fin d := ⟨d - l, by omega⟩
      have hwk := hw k
      change (Polynomial.lcoeff (ZMod p) l) Ppoly = 0
      unfold Ppoly
      rw [map_sum]
      have hreidx : ∑ t ∈ Finset.Icc 1 r,
            (Polynomial.lcoeff (ZMod p) l)
              (∑ a : ZMod p, Polynomial.C (c t a) * (Polynomial.X + Polynomial.C a) ^ (s + t)) =
          ∑ ja : Fin r × Fin p,
            w ja * modP p (normDiffEntry p d hp_odd ja.1.1 ja.2.1 k.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_bij (fun t ht => (⟨r - t, by rw [Finset.mem_Icc] at ht; omega⟩ : Fin r))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_Icc] at ht₁ ht₂
          have := congr_arg Fin.val heq
          dsimp at this
          omega
        · intro j _
          exact ⟨r - j.1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · intro t ht
          rw [Finset.mem_Icc] at ht
          rw [map_sum]
          refine Finset.sum_bij (fun a _ => toFinP a) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ heq
            have hv : a₁.val = a₂.val := congr_arg Fin.val heq
            rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv]
          · intro b _
            refine ⟨(b.1 : ZMod p), Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only [toFinP]
            exact ZMod.val_natCast_of_lt b.2
          · intro a _
            simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
            have hct : c t a = w (⟨r - t, by omega⟩, toFinP a) := by
              dsimp only [c]; simp only [ht, and_self, ↓reduceDIte]
            rw [hct, modP_normDiffEntry]
            congr 1
            have hdj : d - (r - t) = s + t := by omega
            have hkj : (r - t) ≤ k.1 ↔ l ≤ s + t := by dsimp [k]; omega
            have hcoeff_pow : ((Polynomial.X + Polynomial.C a) ^ (s + t)).coeff l =
                if l ≤ s + t then (((s + t).choose l : ℕ) : ZMod p) * a ^ (s + t - l) else 0 := by
              rw [add_pow]
              change (Polynomial.lcoeff (ZMod p) l) _ = _
              rw [map_sum]
              have hterm : ∀ m ∈ Finset.range (s + t + 1),
                  (Polynomial.lcoeff (ZMod p) l)
                    (Polynomial.X ^ m * Polynomial.C a ^ (s + t - m) * ((s + t).choose m : Polynomial (ZMod p))) =
                  if l = m then (((s + t).choose m : ℕ) : ZMod p) * a ^ (s + t - m) else 0 := by
                intro m _
                rw [Polynomial.lcoeff_apply, ← map_pow, ← map_natCast Polynomial.C]
                have hrew : Polynomial.X ^ m * Polynomial.C (a ^ (s + t - m)) *
                      Polynomial.C (((s + t).choose m : ℕ) : ZMod p) =
                    Polynomial.C ((((s + t).choose m : ℕ) : ZMod p) * a ^ (s + t - m)) * Polynomial.X ^ m := by
                  rw [map_mul]; ring
                rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                split_ifs <;> ring
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
              simp only [Finset.mem_range]
              have hiff : l < s + t + 1 ↔ l ≤ s + t := Nat.lt_succ_iff
              simp only [hiff]
            rw [hcoeff_pow, hdj]
            simp only [hkj]
            split_ifs with hle
            · have hksub : k.1 - (r - t) = s + t - l := by dsimp [k]; omega
              have ha_eq : ((toFinP a).1 : ZMod p) = a := ZMod.natCast_zmod_val a
              rw [hksub, ha_eq, Nat.choose_symm hle]
            · rfl
      rw [hreidx]
      exact hwk
    · change (Polynomial.lcoeff (ZMod p) l) Ppoly = 0
      unfold Ppoly
      rw [map_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      rw [map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      have hdeg : ((Polynomial.X + Polynomial.C a) ^ (s + t)).natDegree ≤ d := by
        calc ((Polynomial.X + Polynomial.C a) ^ (s + t)).natDegree
            ≤ (s + t) * (Polynomial.X + Polynomial.C a).natDegree := Polynomial.natDegree_pow_le
          _ ≤ (s + t) * 1 := Nat.mul_le_mul_left _ (by
              calc (Polynomial.X + Polynomial.C a).natDegree
                  ≤ max Polynomial.X.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_add_le _ _
                _ ≤ 1 := by simp)
          _ = s + t := mul_one _
          _ ≤ d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hconst : Polynomial.C (-Ppoly.coeff 0) + Ppoly = 0 := by
    ext l
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_zero]
    cases l with
    | zero => simp
    | succ l => simp [hcoeff_pos (l + 1) (Nat.succ_pos l)]
  obtain ⟨_, hc0⟩ := shifted_powers_linearIndep hr (-Ppoly.coeff 0) c hconst
  funext ⟨j, b⟩
  have ht_mem : r - j.1 ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hzero := hc0 (r - j.1) ht_mem (b.1 : ZMod p)
  have ht_cond : 1 ≤ r - j.1 ∧ r - j.1 ≤ r := Finset.mem_Icc.1 ht_mem
  dsimp only [c] at hzero
  simp only [ht_cond, and_self, ↓reduceDIte] at hzero
  have hj_eq : (⟨r - (r - j.1), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
  have hb_eq : toFinP (b.1 : ZMod p) = b := Fin.ext (ZMod.val_natCast_of_lt b.2)
  rw [hj_eq, hb_eq] at hzero
  exact hzero

/-- General field linear algebra lemma: if the rows of `M : Matrix ι κ K` are linearly independent,
then `M` has an invertible `ι × ι` column submatrix `M.submatrix id J` (`J` injective, `det ≠ 0`). -/
private lemma exists_injective_submatrix_det_ne_zero {ι κ K : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]
    (M : Matrix ι κ K) (hrows : ∀ w : ι → K, Matrix.vecMul w M = 0 → w = 0) :
    ∃ J : ι → κ, Function.Injective J ∧ (M.submatrix id J).det ≠ 0 := by
  have hinjT : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hw
    exact hrows w hw
  have hrank : M.rank = Fintype.card ι := by
    rw [← Matrix.rank_transpose M]
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hinjT, Module.finrank_fintype_fun_eq_card]
  have hrange_top : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = Module.finrank K (ι → K)
    rw [hrank, Module.finrank_fintype_fun_eq_card]
  have hspan_top : Submodule.span K (Set.range M.col) = ⊤ := by
    rw [eq_top_iff, ← hrange_top]
    rintro v ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply]
    have hmul : M.mulVec x = ∑ k : κ, x k • M.col k := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent K (Set.range M.col)
  rw [hspan_top] at hB_span
  have hB_fin : Finite B := Set.Finite.to_subtype ((Set.finite_range M.col).subset hB_sub)
  let : Fintype B := Fintype.ofFinite B
  have hB_span' : Submodule.span K (Set.range (Subtype.val : B → (ι → K))) = ⊤ := by
    simpa [Subtype.range_coe_subtype] using hB_span
  let b : Module.Basis B K (ι → K) := Module.Basis.mk hB_li (le_of_eq hB_span'.symm)
  have hcard : Fintype.card ι = Fintype.card B := by
    rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
  let e : ι ≃ B := Fintype.equivOfCardEq hcard
  let J : ι → κ := fun i => Classical.choose (hB_sub (e i).2)
  have hJ_col : ∀ i : ι, M.col (J i) = (e i).1 := fun i =>
    Classical.choose_spec (hB_sub (e i).2)
  have hJ_inj : Function.Injective J := by
    intro i₁ i₂ heq
    apply e.injective
    apply Subtype.ext
    rw [← hJ_col i₁, ← hJ_col i₂, heq]
  set A : Matrix ι ι K := M.submatrix id J
  have hA_col : ∀ i : ι, A.col i = (e i).1 := by
    intro i
    ext r
    exact congr_fun (hJ_col i) r
  have hA_li : LinearIndependent K A.col := by
    have hcomp : A.col = Subtype.val ∘ e := funext hA_col
    rw [hcomp]
    exact hB_li.comp e e.injective
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hsum : ∑ i : ι, x i • A.col i = 0 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using congr_fun hx r
    funext i
    exact (Fintype.linearIndependent_iff.1 hA_li) x hsum i
  have hA_surj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.1 hA_inj
  let eqv : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofBijective A.mulVecLin ⟨hA_inj, hA_surj⟩
  let C : Matrix ι ι K := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hCA : C * A = 1 := by
    apply LinearMap.toMatrix'.symm.injective
    apply LinearMap.ext
    intro x
    change (C * A).mulVec x = (1 : Matrix ι ι K).mulVec x
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    change C.mulVecLin (eqv x) = x
    have hC : C.mulVecLin = eqv.symm.toLinearMap := by
      dsimp [C]
      exact Matrix.toLin'_toMatrix' eqv.symm.toLinearMap
    rw [hC]
    exact eqv.symm_apply_apply x
  exact ⟨J, hJ_inj, Matrix.det_ne_zero_of_left_inverse hCA⟩

/-- Obstructing polynomial for ALL odd primes `p` and ALL `d : ℕ`: there exists a monic binomially
normalized polynomial over `ℤ_(p)` vanishing at every `n ∈ range (p * excessRadixSum p d)`. -/
theorem exists_localization_vanishing_binomPoly_odd {p d : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2) :
    ∃ c : ℕ → pLocalSubring p, c d = 1 ∧
      ∀ n ∈ Finset.range (p * excessRadixSum p d),
        (∑ k ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k).eval (n : ℚ) = 0 := by
  set r := excessRadixSum p d
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · refine ⟨fun _ => 1, rfl, ?_⟩
    simp [hr0]
  · have hp_pos : 0 < p := hp.out.pos
    have hpr_lt_d : p * r < d := mul_excessRadixSum_lt hp.out.two_le hr_pos
    have hr_lt_d : r < d := lt_of_le_of_lt (Nat.le_mul_of_pos_left r hp_pos) hpr_lt_d
    let M : Matrix (Fin r × Fin p) (Fin d) (pLocalSubring p) :=
      fun ja k => normDiffEntry p d hp_odd ja.1.1 ja.2.1 k.1
    let v : Fin r × Fin p → pLocalSubring p :=
      fun ja => normDiffEntry p d hp_odd ja.1.1 ja.2.1 d
    let Mbar : Matrix (Fin r × Fin p) (Fin d) (ZMod p) := M.map (modP p)
    have hrows : ∀ w : Fin r × Fin p → ZMod p, Matrix.vecMul w Mbar = 0 → w = 0 := by
      intro w hw
      refine reduced_normDiffMatrix_rows_indep hp_odd hr_pos w fun k => ?_
      exact congr_fun hw k
    obtain ⟨J, hJ_inj, hdet_ne⟩ := exists_injective_submatrix_det_ne_zero Mbar hrows
    let A : Matrix (Fin r × Fin p) (Fin r × Fin p) (pLocalSubring p) := M.submatrix id J
    have hA_det_unit : IsUnit A.det := by
      rw [isUnit_pLocalSubring_iff, RingHom.map_det (modP p) A]
      exact hdet_ne
    let u : Fin r × Fin p → pLocalSubring p := A⁻¹.mulVec (-v)
    have hAu : A.mulVec u = -v := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det_unit, Matrix.one_mulVec]
    -- Extend `u` to `c_low : Fin d → pLocalSubring p` supported on `Set.range J`
    let cLow : Fin d → pLocalSubring p := fun k =>
      if hk : ∃ x : Fin r × Fin p, J x = k then u (Classical.choose hk) else 0
    have hcLow_J : ∀ x : Fin r × Fin p, cLow (J x) = u x := by
      intro x
      have hx : ∃ y, J y = J x := ⟨x, rfl⟩
      dsimp only [cLow]
      simp only [hx, ↓reduceDIte]
      congr 1
      exact hJ_inj (Classical.choose_spec hx)
    have hMcLow : M.mulVec cLow = -v := by
      rw [← hAu]
      funext ja
      simp only [Matrix.mulVec, dotProduct]
      symm
      calc ∑ x : Fin r × Fin p, A ja x * u x
          = ∑ x : Fin r × Fin p, M ja (J x) * cLow (J x) := by
            refine Finset.sum_congr rfl fun x _ => by rw [hcLow_J]; rfl
        _ = ∑ k ∈ Finset.univ.image J, M ja k * cLow k := by
            rw [Finset.sum_image (fun x _ y _ hxy => hJ_inj hxy)]
        _ = ∑ k : Fin d, M ja k * cLow k := by
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_
            have hnot : ¬ ∃ x, J x = k := by
              rintro ⟨x, rfl⟩
              exact hk_not (Finset.mem_image_of_mem J (Finset.mem_univ x))
            dsimp only [cLow]
            simp only [hnot, ↓reduceDIte, mul_zero]
    let c : ℕ → pLocalSubring p := fun k =>
      if hk : k < d then cLow ⟨k, hk⟩ else if k = d then 1 else 0
    have hcd : c d = 1 := by simp [c]
    set F : Polynomial ℚ :=
      ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k
    -- Show `fwdDiffStep p j F a = 0` for all `j < r, a < p`
    have hfwd0 : ∀ (j : Fin r) (a : Fin p), fwdDiffStep p j.1 F (a.1 : ℚ) = 0 := by
      intro j a
      rw [fwdDiffStep_binomPoly_eq hp_odd j.1 a.1 (fun k => (c k : ℚ))]
      have hsum0 : ∑ k ∈ Finset.range (d + 1), (normDiffEntry p d hp_odd j.1 a.1 k : ℚ) * (c k : ℚ) = 0 := by
        rw [Finset.sum_range_succ, hcd]
        have hlow : ∑ k ∈ Finset.range d, (normDiffEntry p d hp_odd j.1 a.1 k : ℚ) * (c k : ℚ) =
            ((pLocalSubring p).subtype (M.mulVec cLow (j, a))) := by
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          rw [← Fin.sum_univ_eq_sum_range (fun k => (normDiffEntry p d hp_odd j.1 a.1 k : ℚ) * (c k : ℚ))]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [c, k.2, ↓reduceDIte]
          rfl
        rw [hlow, hMcLow]
        change ((pLocalSubring p).subtype (-v (j, a))) + (v (j, a) : ℚ) * 1 = 0
        rw [map_neg]
        change -(v (j, a) : ℚ) + (v (j, a) : ℚ) * 1 = 0
        ring
      rw [hsum0, mul_zero]
    -- Induct on `j < r` to deduce `F.eval (a + p * j) = 0` for all `a < p, j < r`
    have hgrid0 : ∀ j < r, ∀ a < p, F.eval ((a + p * j : ℕ) : ℚ) = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj a ha
        have h0 := hfwd0 ⟨j, hj⟩ ⟨a, ha⟩
        unfold fwdDiffStep at h0
        rw [Finset.sum_range_succ] at h0
        have hprev0 : ∑ t ∈ Finset.range j,
            (-1 : ℚ) ^ (j - t) * (j.choose t : ℚ) * F.eval ((a : ℚ) + (p : ℚ) * (t : ℚ)) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hcast : (a : ℚ) + (p : ℚ) * (t : ℚ) = ((a + p * t : ℕ) : ℚ) := by push_cast; ring
          rw [hcast, ih t ht (lt_trans ht hj) a ha, mul_zero]
        rw [hprev0, zero_add] at h0
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul] at h0
        have hcast : ((a + p * j : ℕ) : ℚ) = (a : ℚ) + (p : ℚ) * (j : ℚ) := by push_cast; ring
        rw [hcast]
        exact h0
    refine ⟨c, hcd, fun n hn => ?_⟩
    rw [Finset.mem_range] at hn
    have hmod_lt : n % p < p := Nat.mod_lt n hp_pos
    have hdiv_lt : n / p < r := (Nat.div_lt_iff_lt_mul hp_pos).2 (by rw [mul_comm]; exact hn)
    have hdm : n % p + p * (n / p) = n := by
      rw [add_comm]; exact Nat.div_add_mod n p
    rw [← hdm]
    exact hgrid0 (n / p) hdiv_lt (n % p) hmod_lt

/-! ## Section 5: Unified Falling-Factorial Divisibility, Main Equivalences, CRT Theorem & Corollaries -/

/-- **Main Structural Theorem (Localization Vanishing — ALL primes `p`, ALL `d : ℕ`)**:
Over `ℤ_(p) = pLocalSubring p`, there exists a monic binomially normalized polynomial of degree `d`
vanishing identically on `{0, 1, …, p * excessRadixSum p d - 1}`. -/
theorem exists_localization_vanishing_binomPoly {p d : ℕ} [hp : Fact p.Prime] :
    ∃ c : Fin (d + 1) → pLocalSubring p, c ⟨d, Nat.lt_succ_self d⟩ = 1 ∧
      ∀ n ∈ Finset.range (p * excessRadixSum p d),
        (∑ k : Fin (d + 1),
          Polynomial.C ((d.choose k.1 : ℚ) * (c k : ℚ)) * Polynomial.X ^ k.1).eval (n : ℚ) = 0 := by
  have hnat : ∃ c : ℕ → pLocalSubring p, c d = 1 ∧
      ∀ n ∈ Finset.range (p * excessRadixSum p d),
        (∑ k ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k).eval (n : ℚ) = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      exact exists_localization_vanishing_binomPoly_two d
    · exact exists_localization_vanishing_binomPoly_odd hp2
  rcases hnat with ⟨c, hcd, hvan⟩
  refine ⟨fun k => c k.1, hcd, fun n hn => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((d.choose k : ℚ) * (c k : ℚ)) * Polynomial.X ^ k)]
  exact hvan n hn

/-- Falling-factorial divisibility over any characteristic-zero integral domain `R`:
if `F ∈ R[X]` vanishes at `0, 1, …, N - 1`, then `∏_{n < N} (X - n) ∣ F` in `R[X]`. -/
private lemma prod_X_sub_nat_dvd_of_eval_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (N : ℕ) (F : Polynomial R) (hvan : ∀ n ∈ Finset.range N, F.eval (n : R) = 0) :
    (∏ n ∈ Finset.range N, (Polynomial.X - Polynomial.C (n : R))) ∣ F := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨Q, hQ⟩ := ih (fun n hn => hvan n (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hn))))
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
    refine ⟨Q', ?_⟩
    rw [Finset.prod_range_succ, mul_assoc, ← hQ', hQ]

/-- For every `N : ℕ` and every integer `x : ℤ`, `N!` divides `∏_{n < N} (x - n)` in `ℤ`. -/
private lemma factorial_dvd_prod_int_sub_range (N : ℕ) (x : ℤ) :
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
    · -- `x < 0`: write `x = -(m + 1 : ℤ)` for `m : ℕ`
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x - 1 by omega)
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

/-- **Main Fixed-Divisor Theorem (Exact `p`-adic Extremum — ALL primes `p`, ALL `d : ℕ`)**:
Among integer polynomials `F(X) = ∑ k ≤ d, d.choose k * c k * X ^ k` with `c d = 1`,
`p ^ shiftPrecisionExp p d` is achievable as a universal divisor over `x : ℤ`, while
`p ^ (shiftPrecisionExp p d + 1)` is never achievable. -/
theorem binomPoly_fixedDivisor_padic_exact {p d : ℕ} [hp : Fact p.Prime] :
    (∃ c : ℕ → ℤ, c d = 1 ∧
      ∀ x : ℤ, (p : ℤ) ^ (shiftPrecisionExp p d) ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) ∧
    (∀ c : ℕ → ℤ, c d = 1 →
      ∃ x : ℤ, ¬ ((p : ℤ) ^ (shiftPrecisionExp p d + 1) ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k)) := by
  refine ⟨?_, binomPoly_fixedDivisor_padic_upper⟩
  set r := excessRadixSum p d
  set E := shiftPrecisionExp p d
  obtain ⟨cFin, hcFin_top, hvan⟩ := exists_localization_vanishing_binomPoly (p := p) (d := d)
  let cLoc : ℕ → pLocalSubring p := fun k => if hk : k < d + 1 then cFin ⟨k, hk⟩ else 0
  have hcLoc_d : cLoc d = 1 := by
    dsimp only [cLoc]
    simp only [Nat.lt_succ_self d, ↓reduceDIte]
    exact hcFin_top
  -- Build `F_loc : Polynomial (pLocalSubring p)`
  let Floc : Polynomial (pLocalSubring p) :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (((d.choose k : ℕ) : pLocalSubring p) * cLoc k) * Polynomial.X ^ k
  have hFloc_van : ∀ n ∈ Finset.range (p * r), Floc.eval (n : pLocalSubring p) = 0 := by
    intro n hn
    apply Subtype.ext
    have hev : (pLocalSubring p).subtype (Floc.eval (n : pLocalSubring p)) =
        (∑ k : Fin (d + 1),
          Polynomial.C ((d.choose k.1 : ℚ) * (cFin k : ℚ)) * Polynomial.X ^ k.1).eval (n : ℚ) := by
      dsimp only [Floc]
      change (pLocalSubring p).subtype (Polynomial.evalRingHom (n : pLocalSubring p) _) =
        Polynomial.evalRingHom (n : ℚ) _
      rw [map_sum, map_sum, map_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun k =>
        (pLocalSubring p).subtype
          (Polynomial.evalRingHom (n : pLocalSubring p)
            (Polynomial.C (((d.choose k : ℕ) : pLocalSubring p) * cLoc k) * Polynomial.X ^ k)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cLoc, k.2, ↓reduceDIte, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X, map_mul, map_pow, map_natCast]
      rfl
    change (pLocalSubring p).subtype (Floc.eval (n : pLocalSubring p)) = 0
    rw [hev]
    exact hvan n hn
  obtain ⟨Q, hQ⟩ := prod_X_sub_nat_dvd_of_eval_zero (p * r) Floc hFloc_van
  -- Therefore `((p : pLocalSubring p) ^ E) ∣ Floc.eval (x : pLocalSubring p)` for every `x : ℤ`
  have hFloc_dvd : ∀ x : ℤ, ((p : pLocalSubring p) ^ E) ∣ Floc.eval (x : pLocalSubring p) := by
    intro x
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod_eq : ∏ n ∈ Finset.range (p * r),
          (Polynomial.X - Polynomial.C (n : pLocalSubring p)).eval (x : pLocalSubring p) =
        ((∏ n ∈ Finset.range (p * r), (x - (n : ℤ)) : ℤ) : pLocalSubring p) := by
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun n _ => by simp
    rw [hprod_eq]
    have hfac_dvd_prod : (((p * r).factorial : ℕ) : pLocalSubring p) ∣
        ((∏ n ∈ Finset.range (p * r), (x - (n : ℤ)) : ℤ) : pLocalSubring p) := by
      obtain ⟨q, hq⟩ := factorial_dvd_prod_int_sub_range (p * r) x
      exact ⟨(q : pLocalSubring p), by rw [hq]; push_cast; rfl⟩
    have hpE_dvd_fac : ((p : pLocalSubring p) ^ E) ∣ (((p * r).factorial : ℕ) : pLocalSubring p) := by
      have hnat : p ^ E ∣ (p * r).factorial := by
        dsimp only [E, r]
        rw [shiftPrecisionExp_eq_padicValNat_factorial, Nat.padicValNat_def]
        exact (multiplicity_dvd_iff _ _).2 (Or.inr le_rfl)
      obtain ⟨q, hq⟩ := hnat
      exact ⟨(q : pLocalSubring p), by rw [hq]; push_cast; rfl⟩
    exact dvd_mul_of_dvd_left (dvd_trans hpE_dvd_fac hfac_dvd_prod) _
  -- Approximate each `cLoc k` (`k < d`) by an integer modulo `p ^ E`, keeping `cInt d = 1`
  let cInt : ℕ → ℤ := fun k =>
    if k = d then 1 else Classical.choose (exists_int_sub_dvd_pow (cLoc k) E)
  have hcInt_d : cInt d = 1 := by simp [cInt]
  have hcInt_approx : ∀ k : ℕ, ((p : pLocalSubring p) ^ E) ∣ (cLoc k - (cInt k : pLocalSubring p)) := by
    intro k
    by_cases hkd : k = d
    · subst hkd
      rw [hcLoc_d, hcInt_d, Int.cast_one, sub_self]
      exact dvd_zero _
    · simp only [cInt, ite_eq_right_iff.2 (fun h => absurd h hkd)]
      exact Classical.choose_spec (exists_int_sub_dvd_pow (cLoc k) E)
  refine ⟨cInt, hcInt_d, fun x => ?_⟩
  apply intCast_dvd_pow_of_pLocalSubring (p := p)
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
  have := dvd_sub (hFloc_dvd x) hdiff_dvd
  simpa only [sub_sub_cancel] using this

/-- **Main Flagship Theorem (Exact Prime-Power Shift-Annihilator First-Precision Threshold)**:
For ANY prime `p`, ANY degree `d : ℕ`, and ANY exponent `m : ℕ`, there exists a degree-`d`
shift-annihilator over `ZMod (p ^ m)` with nonzero target `γ ≠ 0` if and only if
`shiftPrecisionExp p d + 1 ≤ m`. -/
theorem exists_nonzero_shiftAnnihilator_zmod_pow_iff {p d m : ℕ} [hp : Fact p.Prime] :
    (∃ (γ : ZMod (p ^ m)) (A : Finset (ZMod (p ^ m))) (w : ZMod (p ^ m) → ZMod (p ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator d γ A w) ↔ shiftPrecisionExp p d + 1 ≤ m := by
  constructor
  · rintro ⟨γ, A, w, hγne, hA⟩
    by_contra hlt
    push Not at hlt
    have hm_le : m ≤ shiftPrecisionExp p d := by omega
    obtain ⟨c, hcd, hdvd⟩ := (binomPoly_fixedDivisor_padic_exact (p := p) (d := d)).1
    have hdvd_m : ∀ x : ℤ, (p : ℤ) ^ m ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k :=
      fun x => dvd_trans (pow_dvd_pow (p : ℤ) hm_le) (hdvd x)
    exact hγne (shiftAnnihilator_target_eq_zero_of_dvd_binomPoly hcd hdvd_m hA)
  · exact exists_nonzero_shiftAnnihilator_of_ge

/-- **Direct `m = 1` (`ZMod p`) Recovery Corollary**:
Over the prime field `ZMod p`, a degree-`d` shift-annihilator with nonzero target exists if and
only if `digitSum p d ≤ p - 1` (recovering `DISC-0029` / Donahue's `thm:T1`). -/
theorem exists_nonzero_shiftAnnihilator_zmod_prime_iff {p d : ℕ} [hp : Fact p.Prime] :
    (∃ (γ : ZMod p) (A : Finset (ZMod p)) (w : ZMod p → ZMod p),
      γ ≠ 0 ∧ IsShiftAnnihilator d γ A w) ↔ digitSum p d ≤ p - 1 := by
  have htr : ∀ n : ℕ, n = p →
      ((∃ (γ : ZMod n) (A : Finset (ZMod n)) (w : ZMod n → ZMod n),
          γ ≠ 0 ∧ IsShiftAnnihilator d γ A w) ↔
        (∃ (γ : ZMod p) (A : Finset (ZMod p)) (w : ZMod p → ZMod p),
          γ ≠ 0 ∧ IsShiftAnnihilator d γ A w)) := by
    rintro _ rfl
    rfl
  rw [← htr (p ^ 1) (pow_one p), exists_nonzero_shiftAnnihilator_zmod_pow_iff,
    ← shiftPrecisionExp_eq_zero_iff]
  omega

/-- **Direct `m = 2` (`ZMod (p ^ 2)`) Recovery Corollary**:
Over `ZMod (p ^ 2)`, a degree-`d` shift-annihilator with nonzero target exists if and only if
`digitSum p d ≤ p ∧ digitSum p d - d % p ≤ p - 1` (recovering the Tier 0/1 vs Tier 2 threshold of
`zmod_sq_shiftAnnihilator_trichotomy_iff` in `DISC-0029`). -/
theorem exists_nonzero_shiftAnnihilator_zmod_sq_iff {p d : ℕ} [hp : Fact p.Prime] :
    (∃ (γ : ZMod (p ^ 2)) (A : Finset (ZMod (p ^ 2))) (w : ZMod (p ^ 2) → ZMod (p ^ 2)),
      γ ≠ 0 ∧ IsShiftAnnihilator d γ A w) ↔
      digitSum p d ≤ p ∧ digitSum p d - d % p ≤ p - 1 := by
  rw [exists_nonzero_shiftAnnihilator_zmod_pow_iff, ← shiftPrecisionExp_le_one_iff]
  omega

/-- **Bivariate Homogeneous `MvPolynomial (Fin 2)` First-Precision Equivalence**:
Over `ZMod (p ^ m)`, there exist a nonzero scalar `γ ≠ 0`, a finite shift set `A`, and weights `w`
satisfying the formal homogeneous bivariate identity
`∑ a ∈ A, MvPolynomial.C (w a) * (MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1) ^ d = MvPolynomial.C γ * MvPolynomial.X 1 ^ d`
if and only if `shiftPrecisionExp p d + 1 ≤ m`. -/
theorem exists_nonzero_mvPolynomial_shift_identity_zmod_pow_iff {p d m : ℕ} [hp : Fact p.Prime] :
    (∃ (γ : ZMod (p ^ m)) (A : Finset (ZMod (p ^ m))) (w : ZMod (p ^ m) → ZMod (p ^ m)),
      γ ≠ 0 ∧
        ∑ a ∈ A, MvPolynomial.C (w a) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) ^ d =
          MvPolynomial.C γ * MvPolynomial.X (1 : Fin 2) ^ d) ↔
      shiftPrecisionExp p d + 1 ≤ m := by
  rw [← exists_nonzero_shiftAnnihilator_zmod_pow_iff (p := p) (d := d) (m := m)]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, A, w, hγ, hid⟩
    exact ⟨γ, A, w, hγ, (isShiftAnnihilator_iff_mvPolynomial d γ A w).2 hid⟩
  · rintro ⟨γ, A, w, hγ, hA⟩
    exact ⟨γ, A, w, hγ, (isShiftAnnihilator_iff_mvPolynomial d γ A w).1 hA⟩

/-! ### Global Simultaneous Fixed-Divisor Theorem via Chinese Remainder Theorem -/

/-- The exact global simultaneous fixed divisor of monic binomially normalized degree-`d` integer
polynomials: `∏_{p ≤ d prime} p ^ shiftPrecisionExp p d`. -/
def globalBinomFixedDivisor (d : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (d + 1)).filter Nat.Prime, p ^ shiftPrecisionExp p d

/-- `globalBinomFixedDivisor d` is strictly positive for every `d : ℕ`. -/
lemma globalBinomFixedDivisor_pos (d : ℕ) : 0 < globalBinomFixedDivisor d := by
  unfold globalBinomFixedDivisor
  refine Finset.prod_pos fun p hp => ?_
  exact Nat.pow_pos (Finset.mem_filter.1 hp).2.pos

/-- Chinese Remainder Theorem over `ℤ` for any finite pairwise-coprime family of natural moduli. -/
private lemma exists_int_crt {ι : Type*} [DecidableEq ι] (S : Finset ι) (m : ι → ℕ)
    (hcop : (S : Set ι).Pairwise fun i j => Nat.Coprime (m i) (m j)) (f : ι → ℤ) :
    ∃ z : ℤ, ∀ i ∈ S, (m i : ℤ) ∣ (z - f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T ha ih =>
    have hcopT : (T : Set ι).Pairwise fun i j => Nat.Coprime (m i) (m j) :=
      hcop.mono (by simp)
    obtain ⟨zT, hzT⟩ := ih hcopT
    set M := ∏ i ∈ T, m i
    have hcop_aM : Nat.Coprime (m a) M := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      exact hcop (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hi) hne
    have hbez := Nat.gcd_eq_gcd_ab (m a) M
    rw [hcop_aM.gcd_eq_one] at hbez
    let u : ℤ := Nat.gcdA (m a) M
    let v : ℤ := Nat.gcdB (m a) M
    have huv : (m a : ℤ) * u + (M : ℤ) * v = 1 := by simpa [u, v] using hbez.symm
    refine ⟨zT + (M : ℤ) * v * (f a - zT), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hiT
    · have hsub : zT + (M : ℤ) * v * (f i - zT) - f i = (m i : ℤ) * (u * (zT - f i)) := by
        linear_combination (zT - f i) * huv.symm
      rw [hsub]
      exact dvd_mul_right _ _
    · have hmi_dvd_M : (m i : ℤ) ∣ (M : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem m hiT
      have hsub : zT + (M : ℤ) * v * (f a - zT) - f i =
          (zT - f i) + (M : ℤ) * (v * (f a - zT)) := by ring
      rw [hsub]
      exact dvd_add (hzT i hiT) (dvd_mul_of_dvd_left hmi_dvd_M _)

/-- If a family of pairwise coprime natural moduli each divide `z : ℤ`, then their product divides `z`. -/
private lemma prod_dvd_int_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (m : ι → ℕ) (hcop : (S : Set ι).Pairwise fun i j => Nat.Coprime (m i) (m j))
    {z : ℤ} (hdvd : ∀ i ∈ S, (m i : ℤ) ∣ z) :
    ((∏ i ∈ S, m i : ℕ) : ℤ) ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    have h1 : (m a : ℤ) ∣ z := hdvd a (Finset.mem_insert_self a T)
    have h2 : ((∏ i ∈ T, m i : ℕ) : ℤ) ∣ z :=
      ih (hcop.mono (by simp)) (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_aT : Nat.Coprime (m a) (∏ i ∈ T, m i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hcop (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hi)
        (fun heq => ha (heq ▸ hi))
    have hcopZ : IsCoprime (m a : ℤ) ((∏ i ∈ T, m i : ℕ) : ℤ) := by exact_mod_cast hcop_aT.isCoprime
    exact hcopZ.mul_dvd h1 h2

/-- **Global Simultaneous Fixed-Divisor Theorem (ALL `d : ℕ`)**:
1. (**Achievability via CRT**): There exists a monic binomially normalized degree-`d` integer
   polynomial whose values on all `x : ℤ` are divisible by `globalBinomFixedDivisor d`.
2. (**Universal Divisibility Maximality**): Every integer divisor `D : ℕ` dividing all integer
   values of ANY monic binomially normalized degree-`d` integer polynomial satisfies
   `D ∣ globalBinomFixedDivisor d`. -/
theorem global_binomPoly_fixedDivisor_exact (d : ℕ) :
    (∃ c : ℕ → ℤ, c d = 1 ∧
      ∀ x : ℤ, (globalBinomFixedDivisor d : ℤ) ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) ∧
    (∀ (D : ℕ) (c : ℕ → ℤ), c d = 1 →
      (∀ x : ℤ, (D : ℤ) ∣ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) →
        D ∣ globalBinomFixedDivisor d) := by
  let S : Finset ℕ := (Finset.range (d + 1)).filter Nat.Prime
  have hcop : (S : Set ℕ).Pairwise fun p q =>
      Nat.Coprime (p ^ shiftPrecisionExp p d) (q ^ shiftPrecisionExp q d) := by
    intro p hp q hq hpq
    have hp' : p.Prime := (Finset.mem_filter.1 hp).2
    have hq' : q.Prime := (Finset.mem_filter.1 hq).2
    exact ((Nat.coprime_primes hp' hq').2 hpq).pow _ _
  constructor
  · -- Part 1: CRT achievability
    let cLoc : ℕ → ℕ → ℤ := fun p =>
      if hp : p.Prime then
        have : Fact p.Prime := ⟨hp⟩
        Classical.choose (binomPoly_fixedDivisor_padic_exact (p := p) (d := d)).1
      else fun _ => 1
    have hcLoc_spec : ∀ p ∈ S, cLoc p d = 1 ∧
        ∀ x : ℤ, (p : ℤ) ^ shiftPrecisionExp p d ∣
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cLoc p k * x ^ k := by
      intro p hp
      have hp' : p.Prime := (Finset.mem_filter.1 hp).2
      have : Fact p.Prime := ⟨hp'⟩
      simpa only [cLoc, hp', ↓reduceDIte] using
        Classical.choose_spec (binomPoly_fixedDivisor_padic_exact (p := p) (d := d)).1
    let c : ℕ → ℤ := fun k =>
      if k = d then 1 else Classical.choose (exists_int_crt S (fun p => p ^ shiftPrecisionExp p d)
        hcop (fun p => cLoc p k))
    have hcd : c d = 1 := by simp [c]
    have hc_crt : ∀ k, ∀ p ∈ S, ((p ^ shiftPrecisionExp p d : ℕ) : ℤ) ∣ (c k - cLoc p k) := by
      intro k p hp
      by_cases hkd : k = d
      · subst hkd
        rw [hcd, (hcLoc_spec p hp).1, sub_self]
        exact dvd_zero _
      · simp only [c, ite_eq_right_iff.2 (fun h => absurd h hkd)]
        exact Classical.choose_spec (exists_int_crt S (fun p => p ^ shiftPrecisionExp p d)
          hcop (fun p => cLoc p k)) p hp
    refine ⟨c, hcd, fun x => ?_⟩
    unfold globalBinomFixedDivisor
    refine prod_dvd_int_of_pairwise_coprime S (fun p => p ^ shiftPrecisionExp p d) hcop fun p hp => ?_
    have hdiff : (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) -
          (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cLoc p k * x ^ k) =
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * x ^ k * (c k - cLoc p k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hdiff_dvd : ((p ^ shiftPrecisionExp p d : ℕ) : ℤ) ∣
        (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k) -
          (∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cLoc p k * x ^ k) := by
      rw [hdiff]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hc_crt k p hp) _
    have hloc_dvd : ((p ^ shiftPrecisionExp p d : ℕ) : ℤ) ∣
        ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * cLoc p k * x ^ k := by
      push_cast; exact (hcLoc_spec p hp).2 x
    have := dvd_add hdiff_dvd hloc_dvd
    simpa only [sub_add_cancel] using this
  · -- Part 2: Universal divisibility maximality
    intro D c hcd hdvd
    have hD_ne : D ≠ 0 := by
      intro hD0
      subst hD0
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := binomPoly_fixedDivisor_padic_upper (p := 2) (d := d) c hcd
      have h0 : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℤ) * c k * x ^ k = 0 :=
        zero_dvd_iff.1 (by simpa using hdvd x)
      exact hx (h0 ▸ dvd_zero _)
    have hG_ne : globalBinomFixedDivisor d ≠ 0 := Nat.ne_of_gt (globalBinomFixedDivisor_pos d)
    rw [← Nat.factorization_le_iff_dvd hD_ne hG_ne]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      -- Show `D.factorization p ≤ shiftPrecisionExp p d`
      have hfac_le : D.factorization p ≤ shiftPrecisionExp p d := by
        by_contra hgt
        push Not at hgt
        have hpow_dvd_D : p ^ (shiftPrecisionExp p d + 1) ∣ D := by
          rw [Nat.factorization_def D hp] at hgt
          exact (multiplicity_dvd_iff _ _).2 (Or.inr hgt)
        obtain ⟨x, hx⟩ := binomPoly_fixedDivisor_padic_upper (p := p) (d := d) c hcd
        have hpowZ : (p : ℤ) ^ (shiftPrecisionExp p d + 1) ∣ (D : ℤ) := by exact_mod_cast hpow_dvd_D
        exact hx (dvd_trans hpowZ (hdvd x))
      by_cases hpd : p ≤ d
      · have hpS : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩
        have hpow_dvd_G : p ^ shiftPrecisionExp p d ∣ globalBinomFixedDivisor d :=
          Finset.dvd_prod_of_mem (fun q => q ^ shiftPrecisionExp q d) hpS
        have hle_G : shiftPrecisionExp p d ≤ (globalBinomFixedDivisor d).factorization p := by
          rw [Nat.factorization_def _ hp]
          rcases (multiplicity_dvd_iff _ _).1 hpow_dvd_G with h0 | hle
          · exact absurd h0 hG_ne
          · exact hle
        exact le_trans hfac_le hle_G
      · -- `p > d`: `digitSum p d = d ≤ p - 1`, so `shiftPrecisionExp p d = 0`
        have hE0 : shiftPrecisionExp p d = 0 := by
          rw [shiftPrecisionExp_eq_zero_iff]
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · simp [digitSum]
          · have hdig : Nat.digits p d = [d] := Nat.digits_of_lt p d (by omega) (by omega)
            simp [digitSum, hdig]
            omega
        have : D.factorization p = 0 := by omega
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime D hp]
      exact Nat.zero_le _

/-! ### Concrete Exact Evaluations (Zero `native_decide`, Legendre Digit-Sum Formula) -/

/-- Exact evaluation helper via Legendre's formula `(p - 1) * v_p(r!) = r - digitSum p r`. -/
private lemma shiftPrecisionExp_eq_of_eq {p d r v : ℕ} [hp : Fact p.Prime]
    (hr : excessRadixSum p d = r) (hv : (p - 1) * v = r - digitSum p r) :
    shiftPrecisionExp p d = r + v := by
  unfold shiftPrecisionExp
  rw [hr, Nat.padicValNat_def]
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := r) hp.out
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hmul : (p - 1) * multiplicity p r.factorial = (p - 1) * v := by
    rw [hleg, hv]; rfl
  rw [Nat.mul_left_cancel hp1 hmul]

theorem shiftPrecisionExp_3_15 : shiftPrecisionExp 3 15 = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact shiftPrecisionExp_eq_of_eq (p := 3) (d := 15) (r := 3) (v := 1) (by decide) (by decide)

theorem shiftPrecisionExp_3_16 : shiftPrecisionExp 3 16 = 5 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact shiftPrecisionExp_eq_of_eq (p := 3) (d := 16) (r := 4) (v := 1) (by decide) (by decide)

theorem shiftPrecisionExp_5_14 : shiftPrecisionExp 5 14 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact shiftPrecisionExp_eq_of_eq (p := 5) (d := 14) (r := 2) (v := 0) (by decide) (by decide)

theorem shiftPrecisionExp_3_53 : shiftPrecisionExp 3 53 = 23 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact shiftPrecisionExp_eq_of_eq (p := 3) (d := 53) (r := 17) (v := 6) (by decide) (by decide)

theorem shiftPrecisionExp_2_6 : shiftPrecisionExp 2 6 = 3 := by
  exact shiftPrecisionExp_eq_of_eq (p := 2) (d := 6) (r := 2) (v := 1) (by decide) (by decide)

theorem shiftPrecisionExp_2_63 : shiftPrecisionExp 2 63 = 57 := by
  exact shiftPrecisionExp_eq_of_eq (p := 2) (d := 63) (r := 31) (v := 26) (by decide) (by decide)

theorem shiftPrecisionExp_2_64 : shiftPrecisionExp 2 64 = 0 := by
  exact shiftPrecisionExp_eq_of_eq (p := 2) (d := 64) (r := 0) (v := 0) (by decide) (by decide)

theorem shiftPrecisionExp_2_65 : shiftPrecisionExp 2 65 = 1 := by
  exact shiftPrecisionExp_eq_of_eq (p := 2) (d := 65) (r := 1) (v := 0) (by decide) (by decide)

theorem globalBinomFixedDivisor_0 : globalBinomFixedDivisor 0 = 1 := by
  unfold globalBinomFixedDivisor
  have hS : (Finset.range 1).filter Nat.Prime = ∅ := by decide
  rw [hS, Finset.prod_empty]

theorem globalBinomFixedDivisor_3 : globalBinomFixedDivisor 3 = 2 := by
  unfold globalBinomFixedDivisor
  have hS : (Finset.range 4).filter Nat.Prime = {2, 3} := by decide
  have h2 : shiftPrecisionExp 2 3 = 1 :=
    shiftPrecisionExp_eq_of_eq (p := 2) (d := 3) (r := 1) (v := 0) (by decide) (by decide)
  have h3 : shiftPrecisionExp 3 3 = 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 3) 3).2 (by decide)
  rw [hS, Finset.prod_pair (by decide), h2, h3]
  norm_num

theorem globalBinomFixedDivisor_5 : globalBinomFixedDivisor 5 = 6 := by
  unfold globalBinomFixedDivisor
  have hS : (Finset.range 6).filter Nat.Prime = {2, 3, 5} := by decide
  have h2 : shiftPrecisionExp 2 5 = 1 :=
    shiftPrecisionExp_eq_of_eq (p := 2) (d := 5) (r := 1) (v := 0) (by decide) (by decide)
  have h3 : shiftPrecisionExp 3 5 = 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact shiftPrecisionExp_eq_of_eq (p := 3) (d := 5) (r := 1) (v := 0) (by decide) (by decide)
  have h5 : shiftPrecisionExp 5 5 = 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 5) 5).2 (by decide)
  rw [hS, Finset.prod_insert (by decide), Finset.prod_pair (by decide), h2, h3, h5]
  norm_num

theorem globalBinomFixedDivisor_6 : globalBinomFixedDivisor 6 = 8 := by
  unfold globalBinomFixedDivisor
  have hS : (Finset.range 7).filter Nat.Prime = {2, 3, 5} := by decide
  have h3 : shiftPrecisionExp 3 6 = 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 3) 6).2 (by decide)
  have h5 : shiftPrecisionExp 5 6 = 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 5) 6).2 (by decide)
  rw [hS, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    shiftPrecisionExp_2_6, h3, h5]
  norm_num

theorem globalBinomFixedDivisor_16 : globalBinomFixedDivisor 16 = 243 := by
  unfold globalBinomFixedDivisor
  have hS : (Finset.range 17).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
  have h2 : shiftPrecisionExp 2 16 = 0 :=
    (shiftPrecisionExp_eq_zero_iff (p := 2) 16).2 (by decide)
  have h5 : shiftPrecisionExp 5 16 = 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 5) 16).2 (by decide)
  have h7 : shiftPrecisionExp 7 16 = 0 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 7) 16).2 (by decide)
  have h11 : shiftPrecisionExp 11 16 = 0 := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 11) 16).2 (by decide)
  have h13 : shiftPrecisionExp 13 16 = 0 := by
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact (shiftPrecisionExp_eq_zero_iff (p := 13) 16).2 (by decide)
  rw [hS,
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_pair (by decide),
    h2, shiftPrecisionExp_3_16, h5, h7, h11, h13]
  norm_num

theorem firstPrecision_3_16_iff (m : ℕ) :
    (∃ (γ : ZMod (3 ^ m)) (A : Finset (ZMod (3 ^ m))) (w : ZMod (3 ^ m) → ZMod (3 ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator 16 γ A w) ↔ 6 ≤ m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [exists_nonzero_shiftAnnihilator_zmod_pow_iff, shiftPrecisionExp_3_16]

theorem firstPrecision_2_6_iff (m : ℕ) :
    (∃ (γ : ZMod (2 ^ m)) (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator 6 γ A w) ↔ 4 ≤ m := by
  rw [exists_nonzero_shiftAnnihilator_zmod_pow_iff, shiftPrecisionExp_2_6]

theorem firstPrecision_2_63_iff (m : ℕ) :
    (∃ (γ : ZMod (2 ^ m)) (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator 63 γ A w) ↔ 58 ≤ m := by
  rw [exists_nonzero_shiftAnnihilator_zmod_pow_iff, shiftPrecisionExp_2_63]

theorem firstPrecision_2_64_iff (m : ℕ) :
    (∃ (γ : ZMod (2 ^ m)) (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator 64 γ A w) ↔ 1 ≤ m := by
  rw [exists_nonzero_shiftAnnihilator_zmod_pow_iff, shiftPrecisionExp_2_64]

theorem firstPrecision_2_65_iff (m : ℕ) :
    (∃ (γ : ZMod (2 ^ m)) (A : Finset (ZMod (2 ^ m))) (w : ZMod (2 ^ m) → ZMod (2 ^ m)),
      γ ≠ 0 ∧ IsShiftAnnihilator 65 γ A w) ↔ 2 ≤ m := by
  rw [exists_nonzero_shiftAnnihilator_zmod_pow_iff, shiftPrecisionExp_2_65]

end MathDiscovery.PrimePowerShiftPrecision
