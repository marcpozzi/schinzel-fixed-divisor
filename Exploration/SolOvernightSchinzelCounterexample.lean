import Exploration.SolOvernightSchinzelPrimitive
import Exploration.SolOvernightFanoRepeatedLine

namespace SolOvernightFixedDivisor

open MvPolynomial
open scoped Polynomial

noncomputable section

/-- Ordinary primitivity of the monomial coefficients, expressed
as the absence of a common prime factor. -/
def ordinaryPrimitive {σ : Type*} (F : MvPolynomial σ ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ e, ¬(p:ℤ)∣F.coeff e

private lemma schinzelSpecialized_coeff :
    (schinzelDegreeFourteenForm (0:ℤ[X]) 1 Polynomial.X).coeff 11=160 := by
  let Z : ℤ[X] := Polynomial.X
  have h : schinzelDegreeFourteenForm (0:ℤ[X]) 1 Z =
      Polynomial.C 160*Z^11 + Polynomial.C 1280*Z^10 + Polynomial.C 4312*Z^9 +
      Polynomial.C 8448*Z^8 + Polynomial.C 10512*Z^7 + Polynomial.C 8448*Z^6 +
      Polynomial.C 4312*Z^5 + Polynomial.C 1280*Z^4 + Polynomial.C 160*Z^3 := by
    simp only [schinzelDegreeFourteenForm,Polynomial.C_ofNat]
    ring
  change (schinzelDegreeFourteenForm (0:ℤ[X]) 1 Z).coeff 11=160
  rw [h]
  norm_num [Z,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]

theorem schinzelTernaryForm_ordinaryPrimitive : ordinaryPrimitive schinzelTernaryForm := by
  intro p hp
  by_contra! hall
  obtain ⟨G,hG⟩ := (C_dvd_iff_dvd_coeff (p:ℤ) schinzelTernaryForm).2 hall
  let f : MvPolynomial (Fin 3) ℤ →+* ℤ[X] :=
    eval₂Hom Polynomial.C (![0,1,Polynomial.X] : Fin 3→ℤ[X])
  have hspecial : f schinzelTernaryForm=schinzelDegreeFourteenForm (0:ℤ[X]) 1 Polynomial.X := by
    rw [schinzelTernaryForm,map_witness]
    simp [f]
  have hdiv1 : (p:ℤ)∣160 := by
    have hh := congrArg (fun H : MvPolynomial (Fin 3) ℤ ↦ (f H).coeff 11) hG
    rw [hspecial,schinzelSpecialized_coeff,map_mul] at hh
    have hC : f (C (p:ℤ))=Polynomial.C (p:ℤ) := by simp [f]
    rw [hC,Polynomial.coeff_C_mul] at hh
    exact ⟨_,hh⟩
  have heval : eval (![0,1,1] : Fin 3→ℤ) schinzelTernaryForm=38912 := by
    rw [schinzelTernaryForm,map_witness]
    norm_num [schinzelDegreeFourteenForm]
  have hdiv2 : (p:ℤ)∣38912 := by
    rw [← heval,hG,map_mul,eval_C]
    exact dvd_mul_right _ _
  have hpg : p∣Nat.gcd 160 38912 :=
    Nat.dvd_gcd (by exact_mod_cast hdiv1) (by exact_mod_cast hdiv2)
  have hp2 : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
    (hp.dvd_of_dvd_pow (show p∣2^5 from hpg))
  subst p
  apply schinzelTernaryForm_residue_ne_zero
  rw [hG,residuePolynomial,map_mul,map_C]
  have hzero : ((2:ℤ):ZMod 2)=0 := by decide
  change C ((2:ℤ):ZMod 2)*_ = 0
  rw [hzero,C_0,zero_mul]

def integerLinearFactor (a : SolOvernightFano.IntegerVector) : MvPolynomial (Fin 3) ℤ :=
  C (a 0)*X 0+C (a 1)*X 1+C (a 2)*X 2

theorem splits_degreeFourteen_excludes_fixed_divisor_of_residue (F : MvPolynomial (Fin 3) ℤ)
    (hred : residuePolynomial (p := 2) F≠0)
    (hs : ∃ a : Fin 14→SolOvernightFano.IntegerVector, F=∏ i,integerLinearFactor (a i)) :
    ∃ x : Fin 3→ℤ, ¬(512:ℤ)∣eval x F := by
  classical
  obtain ⟨normal,hP⟩ := hs
  have hnormal (i : Fin 14) : SolOvernightFano.reduceVector (normal i)≠0 := by
    intro hi
    apply hred
    rw [residuePolynomial,hP,map_prod]
    apply Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
    have hz (k : Fin 3) : (Int.castRingHom (ZMod 2)) (normal i k)=0 := congrFun hi k
    simp only [integerLinearFactor,map_add,map_mul,map_C,map_X,hz,C_0,zero_mul,add_zero]
  obtain ⟨x,hx⟩ := SolOvernightFano.no_split_degree_fourteen_fixed_divisor normal hnormal
  refine ⟨x,?_⟩
  simpa only [hP,map_prod,integerLinearFactor,map_add,map_mul,eval_C,eval_X,
    SolOvernightFano.productOfLinearForms,SolOvernightFano.zDot] using hx

theorem splits_degreeFourteen_excludes_fixed_divisor (F : MvPolynomial (Fin 3) ℤ)
    (hF : ordinaryPrimitive F)
    (hs : ∃ a : Fin 14→SolOvernightFano.IntegerVector, F=∏ i,integerLinearFactor (a i)) :
    ∃ x : Fin 3→ℤ, ¬(512:ℤ)∣eval x F := by
  classical
  have hred : residuePolynomial (p := 2) F≠0 := by
    obtain ⟨e,he⟩ := hF 2 Nat.prime_two
    intro hz
    have h := congrArg (fun H : MvPolynomial (Fin 3) (ZMod 2) ↦ H.coeff e) hz
    simp only [residuePolynomial,MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_zero] at h
    exact he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  exact splits_degreeFourteen_excludes_fixed_divisor_of_residue F hred hs

/-- The two classes are separated at the fixed divisor 512 in
ordinary degree fourteen and rank three. -/
theorem schinzel_splitting_counterexample :
    (∃ F : MvPolynomial (Fin 3) ℤ, ordinaryPrimitive F ∧ F.IsHomogeneous 14 ∧
      ∀ x : Fin 3→ℤ,(512:ℤ)∣eval x F) ∧
    ¬(∃ F : MvPolynomial (Fin 3) ℤ, ordinaryPrimitive F ∧
      (∃ a : Fin 14→SolOvernightFano.IntegerVector, F=∏ i,integerLinearFactor (a i)) ∧
      ∀ x : Fin 3→ℤ,(512:ℤ)∣eval x F) := by
  refine ⟨⟨schinzelTernaryForm,schinzelTernaryForm_ordinaryPrimitive,
    schinzelTernaryForm_isHomogeneous,schinzelTernaryForm_dvd⟩,?_⟩
  rintro ⟨F,hF,hs,h512⟩
  obtain ⟨x,hx⟩ := splits_degreeFourteen_excludes_fixed_divisor F hF hs
  exact hx (h512 x)

#print axioms schinzel_splitting_counterexample

end

end SolOvernightFixedDivisor
