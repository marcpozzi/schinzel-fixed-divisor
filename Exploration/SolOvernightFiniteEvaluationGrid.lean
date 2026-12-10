import Exploration.SolOvernightStaircaseFeasibilityArithmetic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace SolOvernightFixedDivisor

open MvPolynomial
open scoped Polynomial

lemma dvd_eval_of_finite_univariate_grid {F : ℤ[X]} {d : ℕ} {M : ℤ}
    (hF : F.natDegree≤d) (hgrid : ∀ n : ℕ, n≤d → M∣F.eval n) (x : ℤ) :
    M∣F.eval x := by
  obtain ⟨c,hc⟩ := SolOvernightStaircase.exists_integral_newton_expansion d F hF
  have hd := SolOvernightStaircase.dvd_factorial_mul_newton_on_grid hc hgrid
  rw [hc,Polynomial.eval_finsetSum]
  apply Finset.dvd_sum
  intro n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,mul_comm]
  exact (hd n (by simpa using hn)).trans
    (mul_dvd_mul_right (SolOvernightStaircase.factorial_dvd_descPochhammer_eval n x) (c n))

private theorem alongCoordinate_natDegree {σ : Type*} [Fintype σ]
    (F : MvPolynomial σ ℤ) (g : σ → ℤ[X]) (hg : ∀ i, (g i).natDegree≤1) :
    (F.eval₂ Polynomial.C g).natDegree ≤ F.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  apply le_trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ?_)
    ((Finsupp.degree_eq_sum e).symm.trans_le (MvPolynomial.le_totalDegree he))
  simpa using Polynomial.natDegree_pow_le_of_le (e i) (hg i)

/-- A finite rectangular grid certifies universal integer divisibility of
all evaluations. The grid only needs one more point per coordinate than
the total degree. -/
theorem dvd_eval_of_finite_multivariate_grid {σ : Type*} [Fintype σ]
    {F : MvPolynomial σ ℤ} {d : ℕ} {M : ℤ} (hF : F.totalDegree≤d)
    (hgrid : ∀ x : σ → Fin (d+1), M∣eval (fun i ↦ ((x i).val : ℤ)) F)
    (x : σ → ℤ) : M∣eval x F := by
  classical
  have aux (s : Finset σ) : ∀ y : σ → ℤ,
      (∀ i ∉ s, ∃ n : Fin (d+1), y i=(n.val:ℤ)) → M∣eval y F := by
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      choose p hp using (fun i ↦ hy i (by simp))
      have heq : y=fun i ↦ ((p i).val:ℤ) := funext hp
      rw [heq]
      exact hgrid p
    | insert j s hjs ih =>
      intro y hy
      let g : σ → ℤ[X] := fun i ↦ if i=j then Polynomial.X else Polynomial.C (y i)
      let R := F.eval₂ Polynomial.C g
      have hg (i : σ) : (g i).natDegree≤1 := by
        dsimp [g]
        split <;> simp
      have hR : R.natDegree≤d := (alongCoordinate_natDegree F g hg).trans hF
      have heval (t : ℤ) : R.eval t=eval (Function.update y j t) F := by
        change (Polynomial.evalRingHom t) (eval₂Hom Polynomial.C g F)=_
        rw [map_eval₂Hom]
        change eval₂Hom _ _ F=eval₂Hom _ _ F
        congr 1
        apply ringHom_ext
        · intro r
          simp
        · intro i
          by_cases hi : i=j
          · subst i
            simp [g]
          · simp [g,hi,Function.update_of_ne]
      have hyR (n : ℕ) (hn : n≤d) : M∣R.eval n := by
        rw [heval]
        apply ih
        intro i hi
        by_cases hij : i=j
        · subst i
          exact ⟨⟨n,by omega⟩,by simp⟩
        · obtain ⟨k,hk⟩ := hy i (by simp [hi,hij])
          exact ⟨k,by simpa [Function.update_of_ne hij] using hk⟩
      have hv := dvd_eval_of_finite_univariate_grid hR hyR (y j)
      rw [heval,Function.update_eq_self] at hv
      exact hv
  exact aux Finset.univ x (by simp)

#print axioms dvd_eval_of_finite_multivariate_grid

end SolOvernightFixedDivisor
