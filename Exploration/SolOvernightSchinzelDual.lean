import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.ZMod.Basic

namespace SolOvernightFixedDivisor

open MvPolynomial

noncomputable section

/-- A dual evaluation identity modulo (pK) forces one ordinary coefficient
to vanish modulo (p) whenever every integral evaluation vanishes modulo (pK). -/
theorem coefficient_dvd_of_modular_evaluation_identity {σ S : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype S] {d p K : ℕ} (hK : K≠0) (F : MvPolynomial σ ℤ) (hF : F.IsHomogeneous d)
    (target : σ →₀ ℕ) (sample : S → σ → ℕ) (weights : S → ℕ)
    (hident : ∀ e : σ →₀ ℕ, e.degree=d →
      (∑ j, (weights j : ZMod (p*K)) *
        ∏ t, (sample j t : ZMod (p*K)) ^ e t) =
          if e=target then (K : ZMod (p*K)) else 0)
    (hvalues : ∀ x : σ → ℤ, (↑(p*K) : ℤ)∣eval x F) :
    (p : ℤ)∣F.coeff target := by
  classical
  let Z := ZMod (p*K)
  let f : ℤ →+* Z := Int.castRingHom Z
  have hzero (j : S) : f (eval (fun t ↦ (sample j t : ℤ)) F)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hvalues _)
  have hcomb : (∑ j,(weights j : Z) * f (eval (fun t ↦ (sample j t : ℤ)) F))=0 := by
    simp only [hzero,mul_zero,Finset.sum_const_zero]
  have heval (j : S) : f (eval (fun t ↦ (sample j t : ℤ)) F)=
      ∑ e∈F.support, f (F.coeff e) * ∏ t, (sample j t : Z)^e t := by
    rw [eval_eq',map_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp [f]
  simp only [heval,Finset.mul_sum] at hcomb
  rw [Finset.sum_comm] at hcomb
  have hrw (e : σ →₀ ℕ) (he : e∈F.support) :
      (∑ j,(weights j : Z) * (f (F.coeff e) * ∏ t, (sample j t : Z)^e t)) =
        (if e=target then f (F.coeff e)*(K:Z) else 0) := by
    simp_rw [mul_left_comm (weights _ : Z),← Finset.mul_sum]
    rw [hident e (by simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hF (mem_support_iff.1 he))]
    split <;> simp_all
  simp_rw [Finset.sum_congr rfl hrw] at hcomb
  rw [Finset.sum_eq_single target] at hcomb
  · simp only [ite_true] at hcomb
    have hc : ((↑K * F.coeff target : ℤ) : Z)=0 := by
      simpa [f,mul_comm] using hcomb
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
    push_cast at hd
    rw [mul_comm (p : ℤ),mul_dvd_mul_iff_left (by exact_mod_cast hK)] at hd
    exact hd
  · intro b _ hb
    simp [hb]
  · intro h
    simp [notMem_support_iff.1 h]

#print axioms coefficient_dvd_of_modular_evaluation_identity

end

end SolOvernightFixedDivisor
