import Exploration.SolOvernightPolynomialTranslation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision

namespace SolOvernightFixedDivisor

open Finset
open scoped Polynomial

noncomputable section

variable {σ K : Type*} [Field K]

def coefficientSlice (e : σ →₀ ℕ) (P : (MvPolynomial σ K)[X]) : K[X] :=
  ∑ j ∈ P.support,Polynomial.monomial j ((P.coeff j).coeff e)

@[simp] theorem coefficientSlice_coeff (e : σ →₀ ℕ) (P : (MvPolynomial σ K)[X]) (j : ℕ) :
    (coefficientSlice e P).coeff j=(P.coeff j).coeff e := by
  simp only [coefficientSlice,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [hne]
  · intro hj
    simp [Polynomial.notMem_support_iff.1 hj]

private theorem coeff_taylor_eq_sum {R : Type*} [CommSemiring R] {d n : ℕ}
    (F : R[X]) (b : R) (hd : F.natDegree≤d) :
    (F.taylor b).coeff n =
      ∑ i ∈ Finset.range (d+1),F.coeff i*((Polynomial.X+Polynomial.C b)^i).coeff n := by
  conv_lhs => rw [F.as_sum_range' (d+1) (by omega)]
  rw [map_sum,Polynomial.finsetSum_coeff]
  simp [Polynomial.taylor_monomial,Polynomial.coeff_C_mul]

theorem coefficientSlice_taylor (e : σ →₀ ℕ) (P : (MvPolynomial σ K)[X]) (b : K) :
    coefficientSlice e (P.taylor (MvPolynomial.C b)) =
      (coefficientSlice e P).taylor b := by
  have hd : (coefficientSlice e P).natDegree≤P.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [coefficientSlice_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  ext n
  rw [coefficientSlice_coeff,coeff_taylor_eq_sum P (MvPolynomial.C b) le_rfl,
    coeff_taylor_eq_sum (coefficientSlice e P) b hd,MvPolynomial.coeff_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : (((Polynomial.X : (MvPolynomial σ K)[X])+Polynomial.C (MvPolynomial.C b))^i).coeff n =
      MvPolynomial.C (((Polynomial.X+Polynomial.C b)^i).coeff n) := by
    have heq := Polynomial.coeff_map (p := (((Polynomial.X : K[X])+Polynomial.C b)^i))
      (MvPolynomial.C (σ := σ)) n
    simpa using heq
  rw [he,mul_comm (P.coeff i),MvPolynomial.coeff_C_mul,coefficientSlice_coeff,mul_comm]

theorem taylor_coeff_at_rootMultiplicity_ne_zero (q : K[X]) (hq : q≠0) (b : K) :
    (q.taylor b).coeff (q.rootMultiplicity b)≠0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree,← Polynomial.taylor_apply]
  exact (Polynomial.trailingCoeff_ne_zero).2 ((Polynomial.taylor_eq_zero b q).not.2 hq)

theorem sum_rootMultiplicity_le_natDegree [Fintype K] (P : K[X]) :
    (∑ b : K,P.rootMultiplicity b)≤P.natDegree := by
  classical
  simp only [← Polynomial.count_roots]
  rw [Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _)]
  exact Polynomial.card_roots' P

def restDegree (F : MvPolynomial (Option σ) K) : ℕ :=
  F.support.sup (fun e ↦ exponentWeight e.some)

theorem exists_top_slice {F : MvPolynomial (Option σ) K} (hF : F≠0) :
    ∃ e : σ →₀ ℕ, exponentWeight e=restDegree F ∧
      coefficientSlice e (MvPolynomial.optionEquivLeft K σ F)≠0 := by
  classical
  obtain ⟨e,he,hd⟩ := Finset.exists_mem_eq_sup F.support
    (MvPolynomial.support_nonempty.2 hF) (fun e ↦ exponentWeight e.some)
  refine ⟨e.some,hd.symm,?_⟩
  intro hz
  have h := congrArg (fun q : K[X] ↦ q.coeff (e none)) hz
  rw [coefficientSlice_coeff,MvPolynomial.optionEquivLeft_coeff_some_coeff_none,Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.1 he) h

theorem slice_natDegree_add_weight_le (F : MvPolynomial (Option σ) K)
    (e : σ →₀ ℕ) (h : coefficientSlice e (MvPolynomial.optionEquivLeft K σ F)≠0) :
    (coefficientSlice e (MvPolynomial.optionEquivLeft K σ F)).natDegree +
      exponentWeight e ≤ F.totalDegree := by
  let q := coefficientSlice e (MvPolynomial.optionEquivLeft K σ F)
  have hcoef : q.coeff q.natDegree≠0 := Polynomial.leadingCoeff_ne_zero.2 h
  have he : e.optionElim q.natDegree ∈ F.support := by
    apply MvPolynomial.mem_support_iff.2
    simpa only [q,coefficientSlice_coeff,MvPolynomial.optionEquivLeft_coeff_coeff] using hcoef
  have hle := MvPolynomial.le_totalDegree he
  change exponentWeight (e.optionElim q.natDegree) ≤ _ at hle
  rwa [exponentWeight_optionElim] at hle

theorem taylor_slice_totalDegree_le (F : MvPolynomial (Option σ) K) (b : K) (n : ℕ) :
    (((MvPolynomial.optionEquivLeft K σ F).taylor (MvPolynomial.C b)).coeff n).totalDegree
      ≤ restDegree F := by
  classical
  rw [MvPolynomial.totalDegree,Finset.sup_le_iff]
  intro e he
  by_contra h
  have hz : coefficientSlice e (MvPolynomial.optionEquivLeft K σ F)=0 := by
    ext j
    rw [coefficientSlice_coeff,MvPolynomial.optionEquivLeft_coeff_coeff,Polynomial.coeff_zero]
    by_contra hn
    have hmem := MvPolynomial.mem_support_iff.2 hn
    have hh := Finset.le_sup (f := fun e ↦ exponentWeight e.some) hmem
    exact h (by simpa [exponentWeight,restDegree] using hh)
  have hn := MvPolynomial.mem_support_iff.1 he
  apply hn
  rw [← coefficientSlice_coeff,coefficientSlice_taylor,hz,map_zero,Polynomial.coeff_zero]

#print axioms taylor_slice_totalDegree_le
#print axioms exists_top_slice

end

end SolOvernightFixedDivisor
