import MathDiscovery.SchinzelAllPrime.LowerBound
import MathDiscovery.SchinzelAllPrime.SplitUpperBound
import Mathlib.Data.Nat.Prime.Infinite

/-!
# All-Prime Infinite Family of Counterexamples to Schinzel's Fixed-Divisor Conjecture

This module exposes the complete, self-contained, fail-closed Lean 4 formalization of an
all-prime infinite family of counterexamples to Schinzel's fixed-divisor splitting conjecture
(`D_{d, r} = D^1_{d, r}`), uniformly for **every prime `p ≥ 2`** and **every rank `r ≥ 3`**
at degrees `d_p = p (p² + p + 1)`:

## Main Theorems
1. `schinzel_all_prime_lower_bound`:
   For every prime `p` and `r ≥ 3`, there exists a primitive homogeneous form `F` of degree
   `p (p² + p + 1)` in `r` variables whose every integer value is divisible by `p ^ ((p + 1) ^ 2)`.
2. `schinzel_all_prime_split_upper_bound`:
   For every prime `p` and `r ≥ 3`, NO primitive split homogeneous form `S` of degree
   `p (p² + p + 1)` in `r` variables has fixed divisor divisible by `p ^ ((p + 1) ^ 2)`.
3. `schinzel_all_prime_ratio_bound`:
   For every prime `p` and `r ≥ 3`,
   `p * maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r ≤ maxFixedDivisor (p * (p ^ 2 + p + 1)) r`.
4. `schinzel_all_prime_strict_separation`:
   For every prime `p` and `r ≥ 3`,
   `maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r < maxFixedDivisor (p * (p ^ 2 + p + 1)) r`.
5. `schinzel_unbounded_ratio`:
   For every rank `r ≥ 3` and every bound `M : ℕ`, there exists a degree `d` such that
   `M * maxSplitFixedDivisor d r < maxFixedDivisor d r`.
-/

namespace MathDiscovery.SchinzelAllPrime

open Finset MvPolynomial

/-- A homogeneous integral form `F` of degree `d` in `r` variables is *primitive* if its
coefficients have no non-unit common divisor in `ℤ`. -/
def IsPrimitiveForm {r : ℕ} (d : ℕ) (F : MvPolynomial (Fin r) ℤ) : Prop :=
  F.IsHomogeneous d ∧ ∀ q : ℤ, (∀ m, q ∣ F.coeff m) → IsUnit q

/-- A homogeneous form `F` of degree `d` in `r` variables *splits* over `ℤ` if it is a product
of `d` integral linear forms. -/
def IsSplitForm {r : ℕ} (d : ℕ) (F : MvPolynomial (Fin r) ℤ) : Prop :=
  ∃ L : Fin d → (Fin r → ℤ),
    F = ∏ k : Fin d, ∑ i : Fin r, MvPolynomial.C (L k i) * MvPolynomial.X i

/-- A natural number `N` is a *fixed divisor* of `F` if `N ∣ F(x)` for every `x : Fin r → ℤ`. -/
def IsFixedDivisor {r : ℕ} (F : MvPolynomial (Fin r) ℤ) (N : ℕ) : Prop :=
  ∀ x : Fin r → ℤ, (N : ℤ) ∣ MvPolynomial.eval x F

/-- Set of all fixed divisors achieved by primitive degree-`d` forms in `r` variables. -/
def fixedDivisorSet (d r : ℕ) : Set ℕ :=
  { N : ℕ | ∃ F : MvPolynomial (Fin r) ℤ, IsPrimitiveForm d F ∧ IsFixedDivisor F N }

/-- Set of all fixed divisors achieved by primitive split degree-`d` forms in `r` variables. -/
def splitFixedDivisorSet (d r : ℕ) : Set ℕ :=
  { N : ℕ | ∃ F : MvPolynomial (Fin r) ℤ,
      IsPrimitiveForm d F ∧ IsSplitForm d F ∧ IsFixedDivisor F N }

/-- Schinzel's maximal fixed divisor `D_{d, r}` among all primitive degree-`d` forms in `r` variables. -/
noncomputable def maxFixedDivisor (d r : ℕ) : ℕ :=
  sSup (fixedDivisorSet d r)

/-- Schinzel's maximal split fixed divisor `D^1_{d, r}` among primitive split degree-`d` forms
in `r` variables. -/
noncomputable def maxSplitFixedDivisor (d r : ℕ) : ℕ :=
  sSup (splitFixedDivisorSet d r)

section UniversalUpperBound

/-- Recursive `k`-th forward finite difference of `f : ℤ → ℤ`. -/
private def fwdDiff : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, x => f x
  | k + 1, f, x => fwdDiff k f (x + 1) - fwdDiff k f x

private lemma fwdDiff_add (k : ℕ) (f g : ℤ → ℤ) (x : ℤ) :
    fwdDiff k (fun t => f t + g t) x = fwdDiff k f x + fwdDiff k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_const_mul (k : ℕ) (c : ℤ) (f : ℤ → ℤ) (x : ℤ) :
    fwdDiff k (fun t => c * f t) x = c * fwdDiff k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_mul_const (k : ℕ) (f : ℤ → ℤ) (c : ℤ) (x : ℤ) :
    fwdDiff k (fun t => f t * c) x = fwdDiff k f x * c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih]
    ring

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℤ → ℤ) (x : ℤ) :
    fwdDiff k (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, fwdDiff k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction k generalizing x with
    | zero => simp [fwdDiff]
    | succ k ih => simp [fwdDiff, ih]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [fwdDiff_add, ih]

private lemma fwdDiff_dvd {N : ℤ} {k : ℕ} {f : ℤ → ℤ} (hf : ∀ x, N ∣ f x) (x : ℤ) :
    N ∣ fwdDiff k f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih => exact dvd_sub (ih (x + 1)) (ih x)

private lemma fwdDiff_pow_lt {k n : ℕ} (h : n < k) (x : ℤ) :
    fwdDiff k (fun t => t ^ n) x = 0 := by
  induction k generalizing n x with
  | zero => omega
  | succ k ih =>
    simp only [fwdDiff]
    have hshift : fwdDiff k (fun t => t ^ n) (x + 1) - fwdDiff k (fun t => t ^ n) x =
        fwdDiff k (fun t => (t + 1) ^ n - t ^ n) x := by
      have h1 : ∀ m (g : ℤ → ℤ) y, fwdDiff m g (y + 1) = fwdDiff m (fun t => g (t + 1)) y := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro g y
          simp only [fwdDiff, ihm]
      have h2 : ∀ m (f g : ℤ → ℤ) y, fwdDiff m (fun t => f t - g t) y = fwdDiff m f y - fwdDiff m g y := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm => intro f g y; simp only [fwdDiff, ihm]; ring
      rw [h1, h2]
    rw [hshift]
    have hexp : (fun t : ℤ => (t + 1) ^ n - t ^ n) =
        fun t => ∑ j ∈ Finset.range n, ((n.choose j : ℤ) * t ^ j) := by
      funext t
      rw [add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hexp, fwdDiff_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [fwdDiff_const_mul, ih (by omega), mul_zero]

private lemma fwdDiff_pow_eq (k : ℕ) (x : ℤ) :
    fwdDiff k (fun t => t ^ k) x = (k.factorial : ℤ) := by
  induction k generalizing x with
  | zero => simp [fwdDiff]
  | succ k ih =>
    simp only [fwdDiff]
    have hshift : fwdDiff k (fun t => t ^ (k + 1)) (x + 1) - fwdDiff k (fun t => t ^ (k + 1)) x =
        fwdDiff k (fun t => (t + 1) ^ (k + 1) - t ^ (k + 1)) x := by
      have h1 : ∀ m (g : ℤ → ℤ) y, fwdDiff m g (y + 1) = fwdDiff m (fun t => g (t + 1)) y := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm => intro g y; simp only [fwdDiff, ihm]
      have h2 : ∀ m (f g : ℤ → ℤ) y, fwdDiff m (fun t => f t - g t) y = fwdDiff m f y - fwdDiff m g y := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm => intro f g y; simp only [fwdDiff, ihm]; ring
      rw [h1, h2]
    rw [hshift]
    have hexp : (fun t : ℤ => (t + 1) ^ (k + 1) - t ^ (k + 1)) =
        fun t => ((k + 1 : ℕ) : ℤ) * t ^ k +
          ∑ j ∈ Finset.range k, (((k + 1).choose j : ℤ) * t ^ j) := by
      funext t
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      have hch : (k + 1).choose k = k + 1 := by
        rw [Nat.choose_symm_of_eq_add (show k + 1 = k + 1 from rfl), Nat.choose_one_right]
      rw [hch, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hexp, fwdDiff_add, fwdDiff_const_mul, ih, fwdDiff_sum]
    have hlow : (∑ j ∈ Finset.range k, fwdDiff k (fun t => ((k + 1).choose j : ℤ) * t ^ j) x) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [fwdDiff_const_mul, fwdDiff_pow_lt (Finset.mem_range.mp hj), mul_zero]
    rw [hlow, add_zero, Nat.factorial_succ, Nat.cast_mul]

/-- Recursive multivariable forward difference on `Fin r → ℤ`. -/
private def multiFwdDiff : ∀ {r : ℕ}, (Fin r → ℕ) → ((Fin r → ℤ) → ℤ) → (Fin r → ℤ) → ℤ
  | 0, _, g, x => g x
  | _ + 1, m, g, x =>
      fwdDiff (m 0) (fun t => multiFwdDiff (m ∘ Fin.succ) (fun y => g (Fin.cons t y)) (x ∘ Fin.succ)) (x 0)

private lemma multiFwdDiff_dvd {r : ℕ} {N : ℤ} {g : (Fin r → ℤ) → ℤ}
    (hg : ∀ x, N ∣ g x) (m : Fin r → ℕ) (x : Fin r → ℤ) :
    N ∣ multiFwdDiff m g x := by
  induction r with
  | zero => exact hg x
  | succ r ih =>
    simp only [multiFwdDiff]
    exact fwdDiff_dvd (fun t => ih (fun y => hg (Fin.cons t y)) (m ∘ Fin.succ) (x ∘ Fin.succ)) (x 0)

private lemma multiFwdDiff_add {r : ℕ} (m : Fin r → ℕ) (f g : (Fin r → ℤ) → ℤ) (x : Fin r → ℤ) :
    multiFwdDiff m (fun y => f y + g y) x = multiFwdDiff m f x + multiFwdDiff m g x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [multiFwdDiff]
    have heq : (fun t => multiFwdDiff (m ∘ Fin.succ) (fun y => f (Fin.cons t y) + g (Fin.cons t y)) (x ∘ Fin.succ)) =
        fun t => multiFwdDiff (m ∘ Fin.succ) (fun y => f (Fin.cons t y)) (x ∘ Fin.succ) +
          multiFwdDiff (m ∘ Fin.succ) (fun y => g (Fin.cons t y)) (x ∘ Fin.succ) :=
      funext (fun t => ih (m ∘ Fin.succ) _ _ (x ∘ Fin.succ))
    rw [heq, fwdDiff_add]

private lemma multiFwdDiff_const_mul {r : ℕ} (m : Fin r → ℕ) (c : ℤ) (f : (Fin r → ℤ) → ℤ) (x : Fin r → ℤ) :
    multiFwdDiff m (fun y => c * f y) x = c * multiFwdDiff m f x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [multiFwdDiff]
    have heq : (fun t => multiFwdDiff (m ∘ Fin.succ) (fun y => c * f (Fin.cons t y)) (x ∘ Fin.succ)) =
        fun t => c * multiFwdDiff (m ∘ Fin.succ) (fun y => f (Fin.cons t y)) (x ∘ Fin.succ) :=
      funext (fun t => ih (m ∘ Fin.succ) _ (x ∘ Fin.succ))
    rw [heq, fwdDiff_const_mul]

private lemma multiFwdDiff_sum {r : ℕ} {ι : Type*} (s : Finset ι) (m : Fin r → ℕ)
    (f : ι → (Fin r → ℤ) → ℤ) (x : Fin r → ℤ) :
    multiFwdDiff m (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, multiFwdDiff m (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ {k : ℕ} (m' : Fin k → ℕ) (y : Fin k → ℤ), multiFwdDiff m' (fun _ => 0) y = 0 := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ihk =>
        intro m' y
        simp only [multiFwdDiff, ihk]
        have hzero : ∀ d z, fwdDiff d (fun _ => (0 : ℤ)) z = 0 := by
          intro d; induction d with
          | zero => intro _; rfl
          | succ d ihd => intro z; simp [fwdDiff, ihd]
        exact hzero _ _
    simp [h0]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [multiFwdDiff_add, ih]

private lemma multiFwdDiff_monomial {r : ℕ} (m n : Fin r → ℕ) (x : Fin r → ℤ) :
    multiFwdDiff m (fun y => ∏ i : Fin r, y i ^ n i) x =
      ∏ i : Fin r, fwdDiff (m i) (fun t => t ^ n i) (x i) := by
  induction r with
  | zero => simp [multiFwdDiff]
  | succ r ih =>
    simp only [multiFwdDiff, Fin.prod_univ_succ]
    have hinner : ∀ t : ℤ,
        multiFwdDiff (m ∘ Fin.succ)
          (fun y => (Fin.cons t y : Fin (r + 1) → ℤ) 0 ^ n 0 *
            ∏ i : Fin r, (Fin.cons t y : Fin (r + 1) → ℤ) i.succ ^ n i.succ)
          (x ∘ Fin.succ) =
        t ^ n 0 * ∏ i : Fin r, fwdDiff (m i.succ) (fun s => s ^ n i.succ) (x i.succ) := by
      intro t
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [multiFwdDiff_const_mul]
      exact congrArg (t ^ n 0 * ·) (ih (m ∘ Fin.succ) (n ∘ Fin.succ) (x ∘ Fin.succ))
    simp_rw [hinner]
    rw [fwdDiff_mul_const]

/-- Product of factorials divides factorial of the sum (multinomial integrality). -/
private lemma prod_factorial_dvd_sum_factorial {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ∣ (∑ i ∈ s, f i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hch : (f a).factorial * (∑ i ∈ s, f i).factorial ∣ (f a + ∑ i ∈ s, f i).factorial := by
      refine ⟨(f a + ∑ i ∈ s, f i).choose (f a), ?_⟩
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (f a) (∑ i ∈ s, f i))
      rw [Nat.add_sub_cancel_left] at h
      linarith
    exact dvd_trans (mul_dvd_mul_left _ ih) hch

/-- **Universal Pólya–Schinzel Divisibility Bound**:
Every fixed divisor `N` of a primitive homogeneous form `F` of degree `d` in `r` variables
divides `d !` (and in particular `N ≤ d !`). -/
theorem fixedDivisor_dvd_factorial {r d N : ℕ} {F : MvPolynomial (Fin r) ℤ}
    (hprim : IsPrimitiveForm d F) (hfix : IsFixedDivisor F N) :
    N ∣ d.factorial := by
  -- For EVERY monomial `m : Fin r →₀ ℕ`: `(N : ℤ) ∣ (d.factorial : ℤ) * F.coeff m`!
  have hdvd_all : ∀ m : Fin r →₀ ℕ, (N : ℤ) ∣ (d.factorial : ℤ) * F.coeff m := by
    intro m
    by_cases hm : F.coeff m = 0
    · rw [hm, mul_zero]; exact dvd_zero _
    · have hm_deg : ∑ i : Fin r, m i = d := by
        have h := hprim.1 hm
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
      -- Apply `multiFwdDiff m (fun x => eval x F) 0`:
      have h1 : (N : ℤ) ∣ multiFwdDiff (fun i => m i) (fun x => MvPolynomial.eval x F) 0 :=
        multiFwdDiff_dvd hfix (fun i => m i) 0
      -- Expand `eval x F = ∑ n ∈ F.support, F.coeff n * ∏ i, x i ^ n i`!
      have heval_sum : ∀ x : Fin r → ℤ, MvPolynomial.eval x F =
          ∑ n ∈ F.support, F.coeff n * ∏ i : Fin r, x i ^ n i := by
        intro x
        rw [MvPolynomial.eval_eq']
      simp_rw [heval_sum] at h1
      rw [multiFwdDiff_sum] at h1
      -- Only `n = m` survives because `∑ n i = d = ∑ m i` forces some `n i < m i` if `n ≠ m`!
      have hcoll : (∑ n ∈ F.support, multiFwdDiff (fun i => m i)
            (fun x => F.coeff n * ∏ i : Fin r, x i ^ n i) 0) =
          (∏ i : Fin r, ((m i).factorial : ℤ)) * F.coeff m := by
        rw [Finset.sum_eq_single m]
        · rw [multiFwdDiff_const_mul, multiFwdDiff_monomial]
          simp only [Pi.zero_apply]
          have hfac : (∏ i : Fin r, fwdDiff (m i) (fun t => t ^ m i) (0 : ℤ)) =
              ∏ i : Fin r, ((m i).factorial : ℤ) :=
            Finset.prod_congr rfl (fun i _ => fwdDiff_pow_eq (m i) 0)
          rw [hfac, mul_comm]
        · intro n hn hne
          rw [multiFwdDiff_const_mul, multiFwdDiff_monomial]
          simp only [Pi.zero_apply]
          have hn_deg : ∑ i : Fin r, n i = d := by
            have h := hprim.1 (MvPolynomial.mem_support_iff.mp hn)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
          -- Since `n ≠ m` and `∑ n i = ∑ m i`, there exists `i` with `n i < m i`!
          have hex_lt : ∃ i : Fin r, n i < m i := by
            by_contra hge
            push Not at hge
            have heq : ∀ i : Fin r, n i = m i := by
              have hsum0 : (∑ i : Fin r, (n i - m i)) = 0 := by
                have hadd : (∑ i : Fin r, (n i - m i)) + (∑ i : Fin r, m i) = ∑ i : Fin r, n i := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hge i))
                omega
              intro i
              have hi0 := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
              have hgi := hge i
              omega
            exact hne (Finsupp.ext heq)
          obtain ⟨i, hi⟩ := hex_lt
          have h0 : (∏ j : Fin r, fwdDiff (m j) (fun t => t ^ n j) (0 : ℤ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (fwdDiff_pow_lt hi 0)
          rw [h0, mul_zero]
        · intro hnot; exact absurd (MvPolynomial.mem_support_iff.mpr hm) hnot
      rw [hcoll] at h1
      have hmult : (∏ i : Fin r, ((m i).factorial : ℤ)) ∣ (d.factorial : ℤ) := by
        rw [← hm_deg]
        exact_mod_cast prod_factorial_dvd_sum_factorial Finset.univ (fun i => m i)
      exact dvd_trans h1 (mul_dvd_mul_right hmult (F.coeff m))
  -- Now deduce `N ∣ d.factorial` from primitivity of `F`!
  let g := Nat.gcd N d.factorial
  have hg_pos : 0 < g := by
    have hd_pos : 0 < d.factorial := Nat.factorial_pos d
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · exfalso
      have : d.factorial = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    · exact hp
  have hcop : Nat.Coprime (N / g) (d.factorial / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdiv_all : ∀ m, ((N / g : ℕ) : ℤ) ∣ F.coeff m := by
    intro m
    have h1 := hdvd_all m
    have hNg : N = g * (N / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N d.factorial)).symm
    have hdg : d.factorial = g * (d.factorial / g) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right N d.factorial)).symm
    rw [hNg, hdg, Nat.cast_mul, Nat.cast_mul, mul_assoc] at h1
    have h2 : ((N / g : ℕ) : ℤ) ∣ ((d.factorial / g : ℕ) : ℤ) * F.coeff m :=
      (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (ne_of_gt hg_pos))).mp h1
    have hcopZ : IsCoprime ((N / g : ℕ) : ℤ) ((d.factorial / g : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop
    exact hcopZ.dvd_of_dvd_mul_left h2
  have hunit : IsUnit ((N / g : ℕ) : ℤ) := hprim.2 _ hdiv_all
  have hq1 : N / g = 1 := by
    simpa only [Int.natAbs_natCast] using Int.isUnit_iff_natAbs_eq.mp hunit
  have hNg : N = g := by
    calc
      N = g * (N / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N d.factorial)).symm
      _ = g * 1 := by rw [hq1]
      _ = g := mul_one g
  rw [hNg]
  exact Nat.gcd_dvd_right N d.factorial

lemma bddAbove_fixedDivisorSet (d r : ℕ) : BddAbove (fixedDivisorSet d r) := by
  refine ⟨d.factorial, ?_⟩
  rintro N ⟨F, hprim, hfix⟩
  exact Nat.le_of_dvd (Nat.factorial_pos d) (fixedDivisor_dvd_factorial hprim hfix)

lemma bddAbove_splitFixedDivisorSet (d r : ℕ) : BddAbove (splitFixedDivisorSet d r) := by
  refine ⟨d.factorial, ?_⟩
  rintro N ⟨F, hprim, _, hfix⟩
  exact Nat.le_of_dvd (Nat.factorial_pos d) (fixedDivisor_dvd_factorial hprim hfix)

lemma one_mem_splitFixedDivisorSet (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    1 ∈ splitFixedDivisorSet d r := by
  let i₀ : Fin r := ⟨0, by omega⟩
  refine ⟨(MvPolynomial.X i₀ : MvPolynomial (Fin r) ℤ) ^ d, ?_, ?_, fun _ => one_dvd _⟩
  · constructor
    · simpa using (MvPolynomial.isHomogeneous_X ℤ i₀).pow d
    · intro q hq
      have h1 := hq (Finsupp.single i₀ d)
      have hcoeff : ((MvPolynomial.X i₀ : MvPolynomial (Fin r) ℤ) ^ d).coeff (Finsupp.single i₀ d) = 1 := by
        simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      rw [hcoeff] at h1
      exact isUnit_of_dvd_one h1
  · refine ⟨fun _ i => if i = i₀ then 1 else 0, ?_⟩
    have hfac : ∀ _k : Fin d,
        (∑ i : Fin r, MvPolynomial.C (if i = i₀ then (1 : ℤ) else 0) * MvPolynomial.X i) =
          MvPolynomial.X i₀ := by
      intro _
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne]
      · simp
    rw [Finset.prod_congr rfl (fun k _ => hfac k), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma one_mem_fixedDivisorSet (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    1 ∈ fixedDivisorSet d r := by
  obtain ⟨F, hprim, _, hfix⟩ := one_mem_splitFixedDivisorSet d hr
  exact ⟨F, hprim, hfix⟩

end UniversalUpperBound

section MainTheorems

/-- **Theorem 1 (All-Prime Non-Split Lower Bound)**:
For EVERY prime `p ≥ 2` and EVERY rank `r ≥ 3`, there exists a primitive integral homogeneous
form `F` of degree `p (p² + p + 1)` in `r` variables whose fixed divisor is divisible by
`p ^ ((p + 1) ^ 2)`. -/
theorem schinzel_all_prime_lower_bound {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
    ∃ F : MvPolynomial (Fin r) ℤ,
      IsPrimitiveForm (p * (p ^ 2 + p + 1)) F ∧
      IsFixedDivisor F (p ^ ((p + 1) ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hdeg, hprim, hfix⟩ := exists_primitive_form_lower_bound (p := p) hr
  exact ⟨F, ⟨hdeg, hprim⟩, fun x => by simpa [Nat.cast_pow] using hfix x⟩

/-- **Theorem 2 (All-Prime Split Upper Bound)**:
For EVERY prime `p ≥ 2` and EVERY rank `r ≥ 3`, NO primitive split integral homogeneous form `S`
of degree `p (p² + p + 1)` in `r` variables has fixed divisor divisible by `p ^ ((p + 1) ^ 2)`. -/
theorem schinzel_all_prime_split_upper_bound {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r)
    {S : MvPolynomial (Fin r) ℤ}
    (hprim : IsPrimitiveForm (p * (p ^ 2 + p + 1)) S)
    (hsplit : IsSplitForm (p * (p ^ 2 + p + 1)) S) :
    ¬ IsFixedDivisor S (p ^ ((p + 1) ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, hS_eq⟩ := hsplit
  -- Each linear factor `L k` must be `p`-primitive (otherwise `p` divides all coeffs of `S`!).
  have hLprim : ∀ k, ∃ i, ¬ (p : ℤ) ∣ L k i := by
    intro k
    by_contra hall
    push Not at hall
    have hp_dvd_S : ∀ m, (p : ℤ) ∣ S.coeff m := by
      have hfac_dvd : (p : ℤ) ∣ 1 → False := fun h =>
        hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
      -- Express `S = C p * S'`!
      let Lk' : MvPolynomial (Fin r) ℤ :=
        ∑ i : Fin r, MvPolynomial.C (L k i / (p : ℤ)) * MvPolynomial.X i
      have hLk : (∑ i : Fin r, MvPolynomial.C (L k i) * MvPolynomial.X i) =
          MvPolynomial.C (p : ℤ) * Lk' := by
        simp only [Lk', Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← mul_assoc, ← map_mul, Int.mul_ediv_cancel' (hall i)]
      have hS_mul : S = MvPolynomial.C (p : ℤ) *
          (Lk' * ∏ j ∈ Finset.univ.erase k, ∑ i : Fin r, MvPolynomial.C (L j i) * MvPolynomial.X i) := by
        rw [hS_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hLk, mul_assoc]
      intro m
      rw [hS_mul, MvPolynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    have hunit : IsUnit (p : ℤ) := hprim.2 (p : ℤ) hp_dvd_S
    have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hp.ne_one hp1
  intro hfix
  obtain ⟨x, hx⟩ := split_upper_bound (p := p) hr L hLprim
  have hev : MvPolynomial.eval x S = ∏ k, ∑ i, L k i * x i := by
    simp [hS_eq, map_prod, map_sum, map_mul, MvPolynomial.eval_X]
  have hd := hfix x
  rw [hev, Nat.cast_pow] at hd
  exact hx hd

/-- Prime-power decomposition helper: every positive `n` factors as `p ^ a * M` with `¬ p ∣ M`. -/
private lemma exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    ∃ a M : ℕ, n = p ^ a * M ∧ ¬ p ∣ M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases m with _ | m
        · simp at hm; omega
        · omega
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨a, M, hm_eq, hM⟩ := ih m hm_lt hm_pos
      refine ⟨a + 1, M, ?_, hM⟩
      rw [hm, hm_eq, pow_succ']; ring
    · exact ⟨0, n, by simp, hdvd⟩

/-- **Theorem 3 (All-Prime Quantitative Ratio Separation)**:
For EVERY prime `p ≥ 2` and EVERY rank `r ≥ 3`, letting `d_p = p (p² + p + 1)`:
`p * D^1_{d_p, r} ≤ D_{d_p, r}`. -/
theorem schinzel_all_prime_ratio_bound {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
    p * maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r ≤
      maxFixedDivisor (p * (p ^ 2 + p + 1)) r := by
  let d := p * (p ^ 2 + p + 1)
  let K := (p + 1) ^ 2
  let D1 := maxSplitFixedDivisor d r
  have hne_split : (splitFixedDivisorSet d r).Nonempty :=
    ⟨1, one_mem_splitFixedDivisorSet d (by omega)⟩
  have hbdd_split : BddAbove (splitFixedDivisorSet d r) := bddAbove_splitFixedDivisorSet d r
  have hD1_mem : D1 ∈ splitFixedDivisorSet d r := Nat.sSup_mem hne_split hbdd_split
  have hD1_pos : 0 < D1 := by
    have h1 : 1 ≤ D1 := le_csSup hbdd_split (one_mem_splitFixedDivisorSet d (by omega))
    omega
  obtain ⟨S, hS_prim, hS_split, hS_fix⟩ := hD1_mem
  obtain ⟨a, M, hD1_eq, hM_ndvd⟩ := exists_prime_pow_mul_coprime hp hD1_pos
  have hM_pos : 0 < M := by
    rcases M with _ | M
    · simp at hD1_eq; omega
    · omega
  -- From `schinzel_all_prime_split_upper_bound`, `¬ p ^ K ∣ D1`, so `a < K`!
  have ha_lt : a < K := by
    by_contra hge
    have hK_le : K ≤ a := by omega
    have hK_dvd_D1 : p ^ K ∣ D1 := by
      rw [hD1_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hK_le) M
    have hS_pK : IsFixedDivisor S (p ^ K) := fun x =>
      dvd_trans (Int.natCast_dvd_natCast.mpr hK_dvd_D1) (hS_fix x)
    exact schinzel_all_prime_split_upper_bound hp hr hS_prim hS_split hS_pK
  -- CRT combination of `F` (fixed divisor `p ^ K`) and `S` (fixed divisor `D1`, hence `M`)!
  obtain ⟨F, hF_prim, hF_fix⟩ := schinzel_all_prime_lower_bound hp hr
  have hcop_nat : Nat.Coprime (p ^ K) M :=
    (hp.coprime_iff_not_dvd.mpr hM_ndvd).pow_left K
  have hcop_int : IsCoprime ((p : ℤ) ^ K) (M : ℤ) := by
    simpa [Nat.cast_pow] using Nat.isCoprime_iff_coprime.mpr hcop_nat
  obtain ⟨v, u, huv⟩ := hcop_int
  -- `v * p^K + u * M = 1`! Define `H := C (u * M) * F + C (v * p^K) * S`!
  let H : MvPolynomial (Fin r) ℤ :=
    MvPolynomial.C (u * (M : ℤ)) * F + MvPolynomial.C (v * (p : ℤ) ^ K) * S
  have hH_deg : H.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · have hc := (MvPolynomial.isHomogeneous_C (Fin r) (u * (M : ℤ))).mul hF_prim.1
      rwa [zero_add] at hc
    · have hc := (MvPolynomial.isHomogeneous_C (Fin r) (v * (p : ℤ) ^ K)).mul hS_prim.1
      rwa [zero_add] at hc
  have hH_fix : IsFixedDivisor H (p ^ K * M) := by
    intro x
    have h1 : (p : ℤ) ^ K ∣ MvPolynomial.eval x H := by
      simp only [H, map_add, map_mul, MvPolynomial.eval_C]
      have hFx : (p : ℤ) ^ K ∣ MvPolynomial.eval x F := by simpa [Nat.cast_pow] using hF_fix x
      exact dvd_add (dvd_mul_of_dvd_right hFx _)
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have h2 : (M : ℤ) ∣ MvPolynomial.eval x H := by
      simp only [H, map_add, map_mul, MvPolynomial.eval_C]
      have hSx : (M : ℤ) ∣ MvPolynomial.eval x S :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [hD1_eq]; exact dvd_mul_left M _)) (hS_fix x)
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        (dvd_mul_of_dvd_right hSx _)
    obtain ⟨a₁, ha₁⟩ := h1
    obtain ⟨a₂, ha₂⟩ := h2
    refine ⟨v * a₂ + u * a₁, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow]
    linear_combination MvPolynomial.eval x H * huv.symm + (v * (p : ℤ) ^ K) * ha₂ + (u * (M : ℤ)) * ha₁
  -- Divide out the integer content `g` of `H`, and verify `Nat.Coprime (p ^ K * M) g`!
  let g : ℕ := H.support.gcd (fun m => (H.coeff m).natAbs)
  have hH_not_dvd_prime : ∀ q : ℕ, q.Prime → q ∣ p ^ K * M → ¬ ∀ m, (q : ℤ) ∣ H.coeff m := by
    intro q hq hq_dvd hall
    rcases hq.dvd_mul.mp hq_dvd with hqpK | hqM
    · have hqp : q = p := by
        have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqpK
        exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp'
      subst q
      -- Modulo `p`: `H.coeff m = u * M * F.coeff m + v * p^K * S.coeff m ≡ F.coeff m (mod p)`!
      have hp_dvd_F : ∀ m, (p : ℤ) ∣ F.coeff m := by
        intro m
        have hHm := hall m
        simp only [H, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul] at hHm
        have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith [hp.two_le]
        have hp_dvd_pK : (p : ℤ) ∣ (p : ℤ) ^ K := dvd_pow_self (p : ℤ) (by omega)
        have hrel : F.coeff m = (u * (M : ℤ) * F.coeff m + v * (p : ℤ) ^ K * S.coeff m) +
            (p : ℤ) ^ K * (v * F.coeff m - v * S.coeff m) := by
          linear_combination F.coeff m * huv.symm
        rw [hrel]
        exact dvd_add hHm (dvd_mul_of_dvd_left hp_dvd_pK _)
      have hunit := hF_prim.2 (p : ℤ) hp_dvd_F
      have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
      exact hp.ne_one hp1
    · -- `q ∣ M`: modulo `q`, `H.coeff m ≡ S.coeff m (mod q)`!
      have hq_dvd_S : ∀ m, (q : ℤ) ∣ S.coeff m := by
        intro m
        have hHm := hall m
        simp only [H, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul] at hHm
        have hqM_Z : (q : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hqM
        have hrel : S.coeff m = (u * (M : ℤ) * F.coeff m + v * (p : ℤ) ^ K * S.coeff m) +
            (M : ℤ) * (u * S.coeff m - u * F.coeff m) := by
          linear_combination S.coeff m * huv.symm
        rw [hrel]
        exact dvd_add hHm (dvd_mul_of_dvd_left hqM_Z _)
      have hunit := hS_prim.2 (q : ℤ) hq_dvd_S
      have hq1 : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
      exact hq.ne_one hq1
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · exfalso
      apply hH_not_dvd_prime p hp (dvd_mul_of_dvd_left (dvd_pow_self p (by dsimp only [K]; positivity)) M)
      intro m
      by_cases hm : m ∈ H.support
      · have hd : g ∣ (H.coeff m).natAbs := Finset.gcd_dvd hm
        rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
        rw [hd]; exact dvd_zero _
      · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _
    · exact hpos
  have hg_cop : Nat.Coprime (p ^ K * M) g := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : q ∣ p ^ K * M := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ g := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    apply hH_not_dvd_prime q hq hq1
    intro m
    by_cases hm : m ∈ H.support
    · exact Int.natCast_dvd.mpr (dvd_trans hq2 (Finset.gcd_dvd hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _
  have hg_dvd_all : ∀ m, (g : ℤ) ∣ H.coeff m := by
    intro m
    by_cases hm : m ∈ H.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _
  let H_prim : MvPolynomial (Fin r) ℤ :=
    ∑ m ∈ H.support, MvPolynomial.monomial m (H.coeff m / (g : ℤ))
  have hH_prim_coeff : ∀ m, H_prim.coeff m = H.coeff m / (g : ℤ) := by
    intro m
    simp only [H_prim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ H.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [hne]
      · intro hnot; exact absurd hm hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.zero_ediv]
      refine Finset.sum_eq_zero (fun m' hm' => ?_)
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      simp [hne]
  have hg_mul_Hprim : MvPolynomial.C (g : ℤ) * H_prim = H := by
    ext m
    rw [MvPolynomial.coeff_C_mul, hH_prim_coeff]
    exact Int.mul_ediv_cancel' (hg_dvd_all m)
  have hHprim_mem : p ^ K * M ∈ fixedDivisorSet d r := by
    refine ⟨H_prim, ⟨?_, ?_⟩, ?_⟩
    · intro m hm
      have hm' : H.coeff m ≠ 0 := by
        intro h0; apply hm; rw [hH_prim_coeff, h0, Int.zero_ediv]
      exact hH_deg hm'
    · intro q hq
      have hmul_dvd : g * q.natAbs ∣ g := by
        apply Finset.dvd_gcd
        intro m _
        have h1 : (g : ℤ) * q ∣ H.coeff m := by
          obtain ⟨k, hk⟩ := hq m
          refine ⟨k, ?_⟩
          calc
            H.coeff m = (g : ℤ) * H_prim.coeff m := by
              rw [hH_prim_coeff]; exact (Int.mul_ediv_cancel' (hg_dvd_all m)).symm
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
    · intro x
      have hx := hH_fix x
      rw [← hg_mul_Hprim, map_mul, MvPolynomial.eval_C] at hx
      exact (Nat.isCoprime_iff_coprime.mpr hg_cop).dvd_of_dvd_mul_left hx
  have hle_sup : p ^ K * M ≤ maxFixedDivisor d r :=
    le_csSup (bddAbove_fixedDivisorSet d r) hHprim_mem
  have hpow_le : p * D1 ≤ p ^ K * M := by
    rw [hD1_eq, ← mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right hp.pos (by omega : a + 1 ≤ K))
  exact le_trans hpow_le hle_sup

/-- **Theorem 4 (All-Prime Strict Counterexample)**:
For EVERY prime `p ≥ 2` and EVERY rank `r ≥ 3`, Schinzel's conjecture fails strictly at
degree `d_p = p (p² + p + 1)`: `D^1_{d_p, r} < D_{d_p, r}`. -/
theorem schinzel_all_prime_strict_separation {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
    maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r <
      maxFixedDivisor (p * (p ^ 2 + p + 1)) r := by
  have hratio := schinzel_all_prime_ratio_bound hp hr
  have hpos : 0 < maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r := by
    have h1 : 1 ≤ maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r :=
      le_csSup (bddAbove_splitFixedDivisorSet _ r) (one_mem_splitFixedDivisorSet _ (by omega))
    omega
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- **Theorem 5 (Unbounded Ratio Disproof of Schinzel's Conjecture)**:
For EVERY rank `r ≥ 3` and EVERY bound `M : ℕ`, there exists a degree `d` such that
`M * D^1_{d, r} < D_{d, r}`. -/
theorem schinzel_unbounded_ratio {r : ℕ} (hr : 3 ≤ r) (M : ℕ) :
    ∃ d : ℕ, M * maxSplitFixedDivisor d r < maxFixedDivisor d r := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p * (p ^ 2 + p + 1), ?_⟩
  have hratio := schinzel_all_prime_ratio_bound hp_prime hr
  have hpos : 0 < maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r := by
    have h1 : 1 ≤ maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r :=
      le_csSup (bddAbove_splitFixedDivisorSet _ r) (one_mem_splitFixedDivisorSet _ (by omega))
    omega
  have hlt : M * maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r <
      p * maxSplitFixedDivisor (p * (p ^ 2 + p + 1)) r :=
    Nat.mul_lt_mul_of_pos_right (by omega : M < p) hpos
  exact lt_of_lt_of_le hlt hratio

end MainTheorems

end MathDiscovery.SchinzelAllPrime
