import Exploration.SolOvernightStaircaseLocal
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace SolOvernightStaircase

open Polynomial

/-- Every integral polynomial has integral coefficients in the falling
factorial basis, because each basis polynomial is monic in its degree. -/
theorem exists_integral_newton_expansion (d : ℕ) (F : ℤ[X]) (hF : F.natDegree ≤ d) :
    ∃ c : ℕ → ℤ, F = ∑ n ∈ Finset.range (d + 1), C (c n) * descPochhammer ℤ n := by
  induction d generalizing F with
  | zero =>
    refine ⟨fun _ => F.coeff 0, ?_⟩
    simpa using eq_C_of_natDegree_eq_zero (by omega : F.natDegree = 0)
  | succ d ih =>
    let L := C (F.coeff (d+1)) * descPochhammer ℤ (d+1)
    have hdL : L.natDegree ≤ d+1 := by
      dsimp [L]
      exact (natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree])
    have hcL : L.coeff (d+1) = F.coeff (d+1) := by
      dsimp [L]
      have hm := (monic_descPochhammer ℤ (d+1)).coeff_natDegree
      rw [descPochhammer_natDegree] at hm
      rw [coeff_C_mul, hm, mul_one]
    have hR : (F - L).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      by_cases he : n = d+1
      · subst n
        rw [coeff_sub, hcL, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le_of_le hF hdL).trans_lt (by omega))]
    obtain ⟨c, hc⟩ := ih (F-L) hR
    refine ⟨Function.update c (d+1) (F.coeff (d+1)), ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    have hsum : (∑ n ∈ Finset.range (d+1),
        C (Function.update c (d+1) (F.coeff (d+1)) n) * descPochhammer ℤ n) =
        ∑ n ∈ Finset.range (d+1), C (c n) * descPochhammer ℤ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hn))]
    rw [hsum, ← hc, sub_add_cancel]

/-- Divisibility on the integer evaluations implies divisibility of each
Newton coefficient multiplied by the corresponding factorial. -/
theorem dvd_factorial_mul_newton_on_grid {d : ℕ} {F : ℤ[X]} {c : ℕ → ℤ} {M : ℤ}
    (hF : F = ∑ n ∈ Finset.range (d + 1), C (c n) * descPochhammer ℤ n)
    (hval : ∀ n : ℕ, n ≤ d → M ∣ F.eval (n : ℤ)) : ∀ n ≤ d, M ∣ (n.factorial : ℤ) * c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hsum : F.eval (n : ℤ) = ∑ j ∈ Finset.range (n+1),
        c j * ((n.descFactorial j : ℕ) : ℤ) := by
      rw [hF]
      change evalRingHom (n : ℤ) _ = _
      rw [map_sum]
      simp only [coe_evalRingHom, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hnj
      have hj : n < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hnj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero, mul_zero]
    have hprefix : M ∣ ∑ j ∈ Finset.range n, c j * ((n.descFactorial j : ℕ) : ℤ) := by
      apply Finset.dvd_sum
      intro j hj
      have hlt := Finset.mem_range.mp hj
      have hi := ih j hlt (hlt.le.trans hn)
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, mul_comm (c j)]
      exact dvd_mul_of_dvd_left hi _
    have hv := hval n hn
    rw [hsum, Finset.sum_range_succ, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_self, mul_one, mul_comm (c n)] at hv
    simpa using dvd_sub hv hprefix

theorem dvd_factorial_mul_newton {d : ℕ} {F : ℤ[X]} {c : ℕ → ℤ} {M : ℤ}
    (hF : F = ∑ n ∈ Finset.range (d + 1), C (c n) * descPochhammer ℤ n)
    (hval : ∀ x : ℤ, M ∣ F.eval x) : ∀ n ≤ d, M ∣ (n.factorial : ℤ) * c n :=
  dvd_factorial_mul_newton_on_grid hF (fun n _ ↦ hval n)

theorem int_pow_dvd_of_factorization_add {p s f : ℕ} (hp : p.Prime) (hf : f ≠ 0)
    {z : ℤ} (h : (p : ℤ) ^ (s + f.factorization p) ∣ (f : ℤ) * z) :
    (p : ℤ) ^ s ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  · have habs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,
      hp.pow_dvd_iff_le_factorization (mul_ne_zero hf habs),
      Nat.factorization_mul hf habs, Finsupp.add_apply] at h
    rw [← Nat.cast_pow, Int.natCast_dvd, hp.pow_dvd_iff_le_factorization habs]
    omega

/-- At the Pólya bound, dividing out the leading valuation leaves
Newton coefficients divisible by `p` below the last multiple of `p`. -/
theorem exists_ceiling_scaled_newton {p d s : ℕ} (hp : Nat.Prime p)
    (F : ℤ[X]) (hF : F.natDegree ≤ d)
    (heval : ∀ x : ℤ, (p : ℤ) ^ (s + d.factorial.factorization p) ∣ F.eval x) :
    ∃ c : ℕ → ℤ,
      F = C ((p : ℤ) ^ s) * ∑ n ∈ Finset.range (d + 1), C (c n) * descPochhammer ℤ n ∧
      ∀ n < d / p * p, (p : ℤ) ∣ c n := by
  obtain ⟨f, hf⟩ := exists_integral_newton_expansion d F hF
  have hfn (n : ℕ) (hn : n ≤ d) :
      (p : ℤ) ^ s ∣ f n := by
    have h := dvd_factorial_mul_newton hf heval n hn
    have hle := Nat.factorization_le_factorization_of_dvd_right (a := p)
      (Nat.factorial_dvd_factorial hn) (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero d)
    exact int_pow_dvd_of_factorization_add hp (Nat.factorial_ne_zero n)
      (dvd_trans (pow_dvd_pow _ (by omega)) h)
  let c : ℕ → ℤ := fun n => f n / (p : ℤ) ^ s
  refine ⟨c, ?_, ?_⟩
  · rw [Finset.mul_sum, hf]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← mul_assoc, ← C_mul, show (p : ℤ)^s * c n = f n from
      Int.mul_ediv_cancel' (hfn n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))]
  · intro n hn
    have hmul : d / p * p ≤ d := Nat.div_mul_le_self _ _
    have hp_fac : p * n.factorial ∣ d.factorial := by
      have hfactor := Nat.mul_dvd_mul (show p ∣ d / p * p by exact dvd_mul_left _ _)
        (Nat.factorial_dvd_factorial (by omega : n ≤ d / p * p - 1))
      have he : (d / p * p - 1) + 1 = d / p * p := by omega
      have hefac : d / p * p * (d / p * p - 1).factorial = (d / p * p).factorial := by
        have hh := Nat.factorial_succ (d / p * p - 1)
        rw [he] at hh
        exact hh.symm
      rw [hefac] at hfactor
      exact dvd_trans hfactor (Nat.factorial_dvd_factorial hmul)
    have hv := Nat.factorization_le_factorization_of_dvd_right (a := p) hp_fac
      (mul_ne_zero hp.ne_zero (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero d)
    rw [Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero n),
      Finsupp.add_apply, hp.factorization_self] at hv
    have h := dvd_factorial_mul_newton hf heval n (by omega)
    have hsucc : (p : ℤ) ^ (s+1) ∣ f n :=
      int_pow_dvd_of_factorization_add hp (Nat.factorial_ne_zero n)
        (dvd_trans (pow_dvd_pow _ (by omega)) h)
    obtain ⟨u, hu⟩ := hsucc
    refine ⟨u, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero s (Int.natCast_ne_zero.2 hp.ne_zero))
    change (p : ℤ) ^ s * (f n / (p : ℤ) ^ s) = _
    rw [Int.mul_ediv_cancel' (hfn n (by omega)), hu, pow_succ, mul_assoc]

private theorem descPochhammer_eq_prod (K : Type*) [CommRing K] (n : ℕ) :
    descPochhammer K n = ∏ i ∈ Finset.range n, (X - C (i : K)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, Finset.prod_range_succ, ih, C_eq_natCast]

theorem descPochhammer_zmod_mul {p : ℕ} [hp : Fact p.Prime] (r : ℕ) :
    descPochhammer (ZMod p) (r*p) = (X ^ p - X : (ZMod p)[X]) ^ r := by
  have hinitial : descPochhammer (ZMod p) p = (X ^ p - X : (ZMod p)[X]) := by
    rw [descPochhammer_eq_prod, ← prod_sub_C_eq_frobenius p]
    refine Finset.prod_bij (fun i _ => (i : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i hi j hj he
      have h := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using h
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  induction r with
  | zero => simp
  | succ r ih =>
    have hzero : ((p : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← C_eq_natCast, ZMod.natCast_self, map_zero]
    rw [Nat.succ_mul, ← descPochhammer_mul, ih, hinitial, Nat.cast_mul, hzero,
      mul_zero, sub_zero, comp_X, pow_succ]

theorem factorial_factorization_le_before_next_block {p n r : ℕ}
    (hn : n < (r+1)*p) : n.factorial.factorization p ≤ (r*p).factorial.factorization p := by
  by_cases hn' : n ≤ r*p
  · exact Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial hn')
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  · have htail (t : ℕ) (ht : t < p) :
        (r*p+t).factorial.factorization p = (r*p).factorial.factorization p := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hnd : ¬ p ∣ r*p+(t+1) := by
          intro hh
          have hz := Nat.mod_eq_zero_of_dvd hh
          rw [mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt ht] at hz
          omega
        rw [← Nat.add_assoc, Nat.factorial_succ,
          Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.add_assoc] using hnd),
          zero_add, ih (by omega)]
    have hsub : n-r*p < p := by
      rw [Nat.add_mul, one_mul] at hn
      omega
    have he := htail (n-r*p) hsub
    rw [Nat.add_sub_of_le (by omega : r*p ≤ n)] at he
    exact he.le

/-- Values divisible by the valuation of `(rp)!` plus `s` force all
Newton terms below the next block to vanish modulo `p^s`. -/
theorem exists_newton_root_split {p d r s : ℕ} (hp : p.Prime)
    (F : ℤ[X]) (hF : F.natDegree ≤ d)
    (heval : ∀ x : ℤ, (p : ℤ)^(s+(r*p).factorial.factorization p) ∣ F.eval x) :
    ∃ A B : ℤ[X], F = C ((p : ℤ)^s)*A + descPochhammer ℤ ((r+1)*p)*B := by
  obtain ⟨c,hc⟩ := exists_integral_newton_expansion d F hF
  let N := (r+1)*p
  have hterm (j : ℕ) : ∃ A B : ℤ[X], j ≤ d →
      C (c j)*descPochhammer ℤ j = C ((p : ℤ)^s)*A + descPochhammer ℤ N*B := by
    by_cases hj : j ≤ d
    · by_cases hsmall : j < N
      · have hval := dvd_factorial_mul_newton hc heval j hj
        have hle := factorial_factorization_le_before_next_block hsmall
        have hterm := int_pow_dvd_of_factorization_add (s := s) hp (Nat.factorial_ne_zero j)
          (dvd_trans (pow_dvd_pow _ (by omega)) hval)
        obtain ⟨u,hu⟩ := hterm
        refine ⟨C u*descPochhammer ℤ j, 0, fun _ => ?_⟩
        rw [hu, C_mul, mul_zero, add_zero, mul_assoc]
      · have hjge : N ≤ j := by omega
        refine ⟨0, C (c j)*(descPochhammer ℤ (j-N)).comp (X-(N : ℤ[X])), fun _ => ?_⟩
        rw [mul_zero, zero_add]
        have hd := descPochhammer_mul ℤ N (j-N)
        rw [Nat.add_sub_of_le hjge] at hd
        rw [← hd]
        ac_rfl
    · exact ⟨0,0, fun h => (hj h).elim⟩
  choose A B hh using hterm
  refine ⟨∑ j ∈ Finset.range (d+1), A j, ∑ j ∈ Finset.range (d+1), B j, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j hj => hh j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

#print axioms exists_integral_newton_expansion
#print axioms dvd_factorial_mul_newton
#print axioms exists_ceiling_scaled_newton
#print axioms descPochhammer_zmod_mul
#print axioms exists_newton_root_split

end SolOvernightStaircase
