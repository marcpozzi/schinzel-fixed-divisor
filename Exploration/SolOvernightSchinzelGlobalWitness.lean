import Exploration.SolOvernightSchinzelAllRanks
import Exploration.SolOvernightFiniteEvaluationGrid

namespace SolOvernightFixedDivisor

open MvPolynomial
open SolOvernightFano (zDot productOfLinearForms)

def schinzelGlobalNormals : Fin 14 → Fin 3 → ℤ :=
  ![![459634176,459634176,1],![499156992,479395584,1],
    ![499156992,1,212544000],![313556994,1,158644738],
    ![440640000,1,47873027],![28878850,1,369944577],
    ![1,246240000,136629504],![1,186955776,462074626],
    ![1,127671552,463601153],![1,306339328,448084225],
    ![1,364912129,227217152],![1,439796225,225794304],
    ![1,9856001,359251201],![1,49772801,9856001]]

noncomputable def schinzelGlobalSplitForm : MvPolynomial (Fin 3) ℤ :=
  ∏ i, rankLinearForm (schinzelGlobalNormals i)

theorem schinzelGlobalSplitForm_homogeneous : schinzelGlobalSplitForm.IsHomogeneous 14 := by
  classical
  simpa [schinzelGlobalSplitForm] using IsHomogeneous.prod Finset.univ
    (rankLinearForm ∘ schinzelGlobalNormals) (fun _ ↦ 1)
    (fun i _ ↦ rankLinearForm_homogeneous (schinzelGlobalNormals i))

private theorem rankLinearForm_eval_three (a x : Fin 3 → ℤ) :
    eval x (rankLinearForm a)=zDot a x := by
  simp [rankLinearForm,zDot,Fin.sum_univ_three]

private theorem eval_schinzelGlobalSplitForm (x : Fin 3 → ℤ) :
    eval x schinzelGlobalSplitForm=productOfLinearForms schinzelGlobalNormals x := by
  simp [schinzelGlobalSplitForm,productOfLinearForms,rankLinearForm_eval_three]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem schinzelGlobalSplitForm_grid :
    ∀ x y z : Fin 15, (518918400:ℤ) ∣ productOfLinearForms schinzelGlobalNormals
      ![(x.val:ℤ), (y.val:ℤ), (z.val:ℤ)] := by
  decide

theorem schinzelGlobalSplitForm_dvd (x : Fin 3 → ℤ) :
    (518918400:ℤ)∣eval x schinzelGlobalSplitForm := by
  apply dvd_eval_of_finite_multivariate_grid
    schinzelGlobalSplitForm_homogeneous.totalDegree_le
  intro a
  rw [eval_schinzelGlobalSplitForm]
  have ha : (fun i ↦ ((a i).val:ℤ)) =
       ![((a 0).val:ℤ),((a 1).val:ℤ),((a 2).val:ℤ)] := by
    funext i
    fin_cases i <;> rfl
  rw [ha]
  exact schinzelGlobalSplitForm_grid _ _ _

theorem ordinaryPrimitive_iff_residue {σ : Type*} (F : MvPolynomial σ ℤ) :
    ordinaryPrimitive F ↔ ∀ (p : ℕ) (hp : p.Prime), @residuePolynomial σ p ⟨hp⟩ F≠0 := by
  constructor
  · intro h p hp hz
    obtain ⟨e,he⟩ := h p hp
    have hz' := congrArg (fun G : MvPolynomial σ (ZMod p) ↦ G.coeff e) hz
    simp only [residuePolynomial, coeff_map, AddMonoidAlgebra.coeff_zero] at hz'
    exact he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz')
  · intro h p hp
    obtain ⟨e,he⟩ := exists_coeff_ne_zero (h p hp)
    simp only [residuePolynomial, coeff_map] at he
    exact ⟨e,fun hd ↦ he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd)⟩

theorem schinzelGlobalSplitForm_ordinaryPrimitive :
    ordinaryPrimitive schinzelGlobalSplitForm := by
  rw [ordinaryPrimitive_iff_residue]
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [residuePolynomial,schinzelGlobalSplitForm,map_prod]
  apply Finset.prod_ne_zero_iff.2
  intro i _ hzero
  have h : ∀ i : Fin 14, ∃ j : Fin 3, schinzelGlobalNormals i j=1 := by decide
  obtain ⟨j,hj⟩ := h i
  have hz := congrArg (fun G : MvPolynomial (Fin 3) (ZMod p) ↦
    G.coeff (Finsupp.single j 1)) hzero
  simp only [coeff_map, coeff_rankLinearForm,hj,map_one,AddMonoidAlgebra.coeff_zero] at hz
  exact one_ne_zero hz

def schinzelGlobalAdjustment : ℤ :=
  -251012490946245835836347976946246534095226428796697586163200

noncomputable def schinzelGlobalForm : MvPolynomial (Fin 3) ℤ :=
  C 488513025*schinzelTernaryForm + C 549323776*schinzelGlobalSplitForm +
    C schinzelGlobalAdjustment*X 0^14

theorem schinzelGlobalForm_homogeneous : schinzelGlobalForm.IsHomogeneous 14 :=
  ((schinzelTernaryForm_isHomogeneous.C_mul _).add
    (schinzelGlobalSplitForm_homogeneous.C_mul _)).add (isHomogeneous_C_mul_X_pow _ _ _)

theorem schinzelGlobalForm_dvd (x : Fin 3 → ℤ) :
    (1037836800:ℤ)∣eval x schinzelGlobalForm := by
  simp only [schinzelGlobalForm,map_add,map_mul,map_pow,eval_C,eval_X]
  apply dvd_add
  · apply dvd_add
    · exact (show (1037836800:ℤ)∣488513025*512 by decide).trans
        (mul_dvd_mul_left _ (schinzelTernaryForm_dvd x))
    · exact (show (1037836800:ℤ)∣549323776*518918400 by decide).trans
        (mul_dvd_mul_left _ (schinzelGlobalSplitForm_dvd x))
  · exact (show (1037836800:ℤ)∣schinzelGlobalAdjustment by decide).trans (dvd_mul_right _ _)

private theorem eval_schinzelGlobalForm_at_unit :
    eval (![1,0,0] : Fin 3 → ℤ) schinzelGlobalForm=1037836800 := by
  simp only [schinzelGlobalForm,map_add,map_mul,map_pow,eval_C,eval_X,
    schinzelTernaryForm,map_witness,eval_schinzelGlobalSplitForm]
  decide

private theorem residue_schinzelGlobalForm_two :
    residuePolynomial (p := 2) schinzelGlobalForm= residuePolynomial (p := 2) schinzelTernaryForm := by
  have hA : ((488513025:ℤ):ZMod 2)=1 := by decide
  have hB : ((549323776:ℤ):ZMod 2)=0 := by decide
  have hC : (schinzelGlobalAdjustment:ZMod 2)=0 := by decide
  simp only [residuePolynomial,schinzelGlobalForm,map_add,map_mul,map_pow,map_C,map_X]
  change C ((488513025:ℤ):ZMod 2)*_ + C ((549323776:ℤ):ZMod 2)*_ +
    C (schinzelGlobalAdjustment:ZMod 2)*_ = _
  rw [hA,hB,hC,C_1,C_0,one_mul,zero_mul,add_zero,zero_mul,add_zero]

theorem schinzelGlobalForm_ordinaryPrimitive : ordinaryPrimitive schinzelGlobalForm := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hall
  have hv (x : Fin 3 → ℤ) : (p:ℤ)∣eval x schinzelGlobalForm := by
    obtain ⟨G,hG⟩ := (C_dvd_iff_dvd_coeff (p:ℤ) schinzelGlobalForm).2 hall
    rw [hG,map_mul,eval_C]
    exact dvd_mul_right _ _
  have hpD : p∣1037836800 := by
    have hd := hv ![1,0,0]
    rw [eval_schinzelGlobalForm_at_unit] at hd
    exact_mod_cast hd
  have hz : residuePolynomial (p := p) schinzelGlobalForm=0 := by
    ext e
    simp only [residuePolynomial,coeff_map,AddMonoidAlgebra.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hall e)
  by_cases hp2 : p=2
  · subst p
    rw [residue_schinzelGlobalForm_two] at hz
    exact schinzelTernaryForm_residue_ne_zero hz
  have hodd : p∣2027025 := by
    obtain h | h := hp.dvd_mul.1 (show p∣512*2027025 from hpD)
    · have hh : p∣2^9 := h
      exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hh))).elim
    · exact h
  have hA : (488513025:ℤ) = 241*2027025 := by decide
  have hB : (549323776:ℤ) = 1+271*2027025 := by decide
  have hAo : ((2027025:ℤ):ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast hodd)
  have hC : (schinzelGlobalAdjustment:ZMod p)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    exact (show (p:ℤ)∣1037836800 by exact_mod_cast hpD).trans (by decide)
  have ha : ((488513025:ℤ):ZMod p)=0 := by rw [hA,Int.cast_mul,hAo,mul_zero]
  have hb : ((549323776:ℤ):ZMod p)=1 := by
    rw [hB,Int.cast_add,Int.cast_mul,hAo,mul_zero,add_zero,Int.cast_one]
  have hEq : residuePolynomial (p := p) schinzelGlobalForm=
      residuePolynomial (p := p) schinzelGlobalSplitForm := by
    simp only [residuePolynomial,schinzelGlobalForm,map_add,map_mul,map_pow,map_C,map_X]
    change C ((488513025:ℤ):ZMod p)*_ + C ((549323776:ℤ):ZMod p)*_ +
      C (schinzelGlobalAdjustment:ZMod p)*_ = _
    rw [ha,hb,hC,C_0,C_1,zero_mul,one_mul,zero_add,zero_mul,add_zero]
  rw [hEq] at hz
  exact (ordinaryPrimitive_iff_residue _).1 schinzelGlobalSplitForm_ordinaryPrimitive p hp hz

#print axioms schinzelGlobalSplitForm_ordinaryPrimitive
#print axioms schinzelGlobalSplitForm_dvd
#print axioms schinzelGlobalForm_ordinaryPrimitive
#print axioms schinzelGlobalForm_dvd

end SolOvernightFixedDivisor
