import Exploration.SolOvernightMultiplicitySlice
import Mathlib.Data.Fintype.Pi

namespace SolOvernightFixedDivisor

open Finset MvPolynomial

noncomputable section

attribute [local instance] Classical.decEq

variable {K : Type*} [Field K]

private theorem pointMultiplicity_option_le {σ : Type*}
    (F : MvPolynomial (Option σ) K) (a : σ → K) (b : K) (n : ℕ)
    (hG : (((optionEquivLeft K σ F).taylor (C b)).coeff n) ≠ 0) :
    pointMultiplicity F (Option.elim' b a) ≤
      n+pointMultiplicity (((optionEquivLeft K σ F).taylor (C b)).coeff n) a := by
  let G := ((optionEquivLeft K σ F).taylor (C b)).coeff n
  have hτG : translate a G≠0 := fun he ↦ hG (translate_injective a (by simpa using he))
  obtain ⟨s,hs,hw⟩ := exists_coeff_of_lowerDegree hτG
  have hcoef : (translate (Option.elim' b a) F).coeff (s.optionElim n)≠0 := by
    rw [← optionEquivLeft_coeff_coeff,translated_optionEquivLeft,Polynomial.coeff_map]
    exact hs
  simpa only [pointMultiplicity,exponentWeight_optionElim,hw] using
    lowerDegree_le_of_coeff_ne_zero hcoef

private lemma translate_rename {σ τ : Type*} (e : σ ≃ τ) (F : MvPolynomial σ K) (a : τ → K) :
    translate a (rename e F)=rename e (translate (a ∘ e) F) := by
  have h : (translate a).comp (rename (R := K) e)=(rename (R := K) e).comp (translate (a ∘ e)) := by
    ext i
    simp [Function.comp_def]
  exact AlgHom.congr_fun h F

private lemma lowerDegree_rename_le {σ τ : Type*} (e : σ ≃ τ)
    {F : MvPolynomial σ K} (hF : F≠0) : lowerDegree (rename e F)≤lowerDegree F := by
  obtain ⟨s,hs,he⟩ := exists_coeff_of_lowerDegree hF
  have hc : (rename e F).coeff (s.mapDomain e)≠0 := by
    rwa [coeff_rename_mapDomain e e.injective]
  have h := lowerDegree_le_of_coeff_ne_zero hc
  have hw : exponentWeight (s.mapDomain e)=exponentWeight s := by
    unfold exponentWeight
    exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rwa [hw,he] at h

private lemma lowerDegree_rename {σ τ : Type*} (e : σ ≃ τ)
    {F : MvPolynomial σ K} (hF : F≠0) : lowerDegree (rename e F)=lowerDegree F := by
  apply le_antisymm (lowerDegree_rename_le e hF)
  have hne : (rename e F)≠0 := fun he ↦ hF ((renameEquiv K e).injective (by simpa using he))
  have h := lowerDegree_rename_le e.symm hne
  have he : (e.symm ∘ e : σ → σ)=id := funext e.symm_apply_apply
  simpa [rename_rename,he] using h

private lemma pointMultiplicity_rename {σ τ : Type*} (e : σ ≃ τ)
    {F : MvPolynomial σ K} (hF : F≠0) (a : τ → K) :
    pointMultiplicity (rename e F) a=pointMultiplicity F (a ∘ e) := by
  simp only [pointMultiplicity,translate_rename]
  refine lowerDegree_rename e fun h ↦ hF (translate_injective (a ∘ e) ?_)
  simpa using h

variable [Fintype K]

private def GridMultiplicityBound (σ : Type*) [Fintype σ] : Prop :=
  ∀ F : MvPolynomial σ K, F≠0 →
    Fintype.card K*(∑ a : σ → K,pointMultiplicity F a) ≤
      F.totalDegree*(Fintype.card K)^Fintype.card σ

private theorem gridMultiplicityBound_of_equiv (σ τ : Type*) [Fintype τ] (e : σ ≃ τ)
    (h : @GridMultiplicityBound K _ _ σ (Fintype.ofEquiv τ e.symm)) :
    GridMultiplicityBound (K := K) τ := by
  letI : Fintype σ := Fintype.ofEquiv τ e.symm
  intro F hF
  let G := rename (R := K) e.symm F
  have hG : G≠0 := fun h ↦ hF ((renameEquiv K e.symm).injective (by simpa using h))
  have hbound := h G hG
  have hsum : (∑ a : σ → K,pointMultiplicity G a) = ∑ a : τ → K,pointMultiplicity F a := by
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl K))
    intro a
    rw [pointMultiplicity_rename e.symm hF]
    rfl
  have hdeg : G.totalDegree=F.totalDegree := totalDegree_renameEquiv e.symm F
  rwa [hsum,hdeg,Fintype.card_congr e] at hbound

private theorem gridMultiplicityBound_empty : GridMultiplicityBound (K := K) PEmpty := by
  intro F hF
  have hz (a : PEmpty → K) : pointMultiplicity F a=0 := by
    have hτ : translate a F≠0 := fun h ↦ hF (translate_injective a (by simpa using h))
    obtain ⟨e,he,heq⟩ := exists_coeff_of_lowerDegree hτ
    have hzero : e=0 := Finsupp.ext fun x ↦ x.elim
    simpa [pointMultiplicity,hzero] using heq.symm
  simp [hz]

private theorem gridMultiplicityBound_option {σ : Type*} [Fintype σ]
    (h : GridMultiplicityBound (K := K) σ) : GridMultiplicityBound (K := K) (Option σ) := by
  intro F hF
  obtain ⟨e,he,hP⟩ := exists_top_slice hF
  let P := coefficientSlice e (optionEquivLeft K σ F)
  let t := fun b : K ↦ P.rootMultiplicity b
  let G := fun b : K ↦ ((optionEquivLeft K σ F).taylor (C b)).coeff (t b)
  let q := Fintype.card K
  let N := q^Fintype.card σ
  let m := restDegree F
  have hG (b : K) : G b≠0 := by
    intro hz
    have hcoef := taylor_coeff_at_rootMultiplicity_ne_zero P hP b
    apply hcoef
    change (P.taylor b).coeff (t b)=0
    rw [← coefficientSlice_taylor,coefficientSlice_coeff]
    change (G b).coeff e=0
    simp [hz]
  have hdeg (b : K) : (G b).totalDegree≤m := taylor_slice_totalDegree_le F b _
  have ht : (∑ b : K,t b)≤P.natDegree := sum_rootMultiplicity_le_natDegree P
  have htotal : P.natDegree+m≤F.totalDegree := by
    change P.natDegree+restDegree F≤F.totalDegree
    rw [← he]
    exact slice_natDegree_add_weight_le F e hP
  have hsplit : (∑ x : Option σ → K,pointMultiplicity F x) =
      ∑ b : K,∑ a : σ → K,pointMultiplicity F (Option.elim' b a) := by
    rw [← Fintype.sum_prod_type (fun x : K×(σ → K) ↦ pointMultiplicity F (Option.elim' x.1 x.2))]
    apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option σ ↦ K))
    intro x
    congr 1
    funext y
    cases y <;> rfl
  have hstep (b : K) :
      q*(∑ a : σ → K,pointMultiplicity F (Option.elim' b a)) ≤ N*(q*t b+m) := by
    have hpt (a : σ → K) := pointMultiplicity_option_le F a b (t b) (hG b)
    have hs := sum_le_sum (fun a (_ : a∈(univ : Finset (σ → K))) ↦ hpt a)
    have hi := h (G b) (hG b)
    change q*(∑ a : σ → K,pointMultiplicity (G b) a)≤(G b).totalDegree*N at hi
    calc
      q*(∑ a : σ → K,pointMultiplicity F (Option.elim' b a))
        ≤ q*(∑ a : σ → K,(t b+pointMultiplicity (G b) a)) := Nat.mul_le_mul_left q hs
      _ = N*(q*t b)+q*(∑ a : σ → K,pointMultiplicity (G b) a) := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,mul_add]
        change q*(N*t b)+_=_
        ring
      _ ≤ N*(q*t b)+m*N := Nat.add_le_add_left (hi.trans (Nat.mul_le_mul_right N (hdeg b))) _
      _ = _ := by ring
  have hlocal : q*(∑ x : Option σ → K,pointMultiplicity F x) ≤ F.totalDegree*(N*q) := by
    rw [hsplit]
    calc
      _ ≤ ∑ b : K,N*(q*t b+m) := by rw [mul_sum]; exact sum_le_sum fun b _ ↦ hstep b
      _ = (∑ b : K,t b)* (N*q)+m*(N*q) := by
        simp only [mul_add,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
        change N*(q*(∑ b : K,t b))+N*(q*m)=_
        ring
      _ = ((∑ b : K,t b)+m)*(N*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.add_le_add_right ht _).trans htotal)
  rw [Fintype.card_option,pow_succ]
  convert hlocal using 1 <;> congr <;> exact Subsingleton.elim _ _

/-- Multiplicity Schwartz–Zippel on the full finite field grid. -/
theorem sum_pointMultiplicity_mul_card_le {σ : Type*} [Fintype σ]
    (F : MvPolynomial σ K) (hF : F≠0) :
    Fintype.card K*(∑ a : σ → K,pointMultiplicity F a) ≤
      F.totalDegree*(Fintype.card K)^Fintype.card σ := by
  exact (Fintype.induction_empty_option (P := @GridMultiplicityBound K _ _)
    gridMultiplicityBound_of_equiv gridMultiplicityBound_empty
    (fun _ _ ↦ gridMultiplicityBound_option) σ) F hF

#print axioms sum_pointMultiplicity_mul_card_le

end

end SolOvernightFixedDivisor
