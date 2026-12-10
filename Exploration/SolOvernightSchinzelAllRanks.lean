import Exploration.SolOvernightSchinzelCounterexample
import Exploration.SolOvernightFixedDivisorRank

namespace SolOvernightFixedDivisor

open MvPolynomial

noncomputable section

private theorem integerLinearFactor_eq_rankLinearForm (a : Fin 3 → ℤ) :
    integerLinearFactor a = rankLinearForm a := by
  simp [integerLinearFactor,rankLinearForm,Fin.sum_univ_three,add_assoc]

theorem split_degreeFourteen_fixedDivisor_all_ranks {n : ℕ} (hn : 3≤n)
    (F : MvPolynomial (Fin n) ℤ)
    (hprim : residuePolynomial (p := 2) F≠0)
    (hs : ∃ a : Fin 14 → Fin n → ℤ, F=∏ i,rankLinearForm (a i)) :
    ∃ x : Fin n → ℤ, ¬(512:ℤ)∣eval x F := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hh : F.IsHomogeneous 14 := by
    obtain ⟨a,ha⟩ := hs
    rw [ha]
    simpa using IsHomogeneous.prod Finset.univ (rankLinearForm ∘ a) (fun _ ↦ 1)
      (fun i _ ↦ rankLinearForm_homogeneous (a i))
  obtain ⟨G,_,hG,hdiv,hGsplit⟩ := compress_homogeneous_fixedDivisor_rank (p := 2)
    hn (by decide) F hh hprim
  by_contra! h
  obtain ⟨b,hb⟩ := hGsplit hs
  have hs' : ∃ a : Fin 14 → SolOvernightFano.IntegerVector, G=∏ i,integerLinearFactor (a i) :=
    ⟨b,by simpa only [integerLinearFactor_eq_rankLinearForm] using hb⟩
  obtain ⟨x,hx⟩ := splits_degreeFourteen_excludes_fixed_divisor_of_residue G hG hs'
  exact hx (hdiv 512 h x)

/-- The same degree-fourteen separation holds in every rank at least three. -/
theorem schinzel_splitting_counterexample_all_ranks {n : ℕ} (hn : 3≤n) :
    (∃ F : MvPolynomial (Fin n) ℤ, ordinaryPrimitive F ∧ F.IsHomogeneous 14 ∧
      ∀ x : Fin n → ℤ,(512:ℤ)∣eval x F) ∧
    ¬(∃ F : MvPolynomial (Fin n) ℤ, ordinaryPrimitive F ∧
      (∃ a : Fin 14→Fin n→ℤ, F=∏ i,rankLinearForm (a i)) ∧
      ∀ x : Fin n→ℤ,(512:ℤ)∣eval x F) := by
  refine ⟨?_,?_⟩
  · let j : Fin 3 → Fin n := fun i ↦ Fin.castLE hn i
    have hj : Function.Injective j := by
      intro a b h
      exact Fin.ext (congrArg (fun i : Fin n ↦ i.val) h)
    refine ⟨rename j schinzelTernaryForm,?_,schinzelTernaryForm_isHomogeneous.rename_isHomogeneous,?_⟩
    · intro p hp
      obtain ⟨e,he⟩ := schinzelTernaryForm_ordinaryPrimitive p hp
      refine ⟨e.mapDomain j,?_⟩
      rwa [coeff_rename_mapDomain _ hj]
    · intro x
      rw [eval_rename]
      exact schinzelTernaryForm_dvd _
  · rintro ⟨F,hF,hs,hall⟩
    have hred : residuePolynomial (p := 2) F≠0 := by
      obtain ⟨e,he⟩ := hF 2 Nat.prime_two
      intro hz
      have h := congrArg (fun H : MvPolynomial (Fin n) (ZMod 2) ↦ H.coeff e) hz
      simp only [residuePolynomial,MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_zero] at h
      exact he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    obtain ⟨x,hx⟩ := split_degreeFourteen_fixedDivisor_all_ranks hn F hred hs
    exact hx (hall x)

#print axioms split_degreeFourteen_fixedDivisor_all_ranks
#print axioms schinzel_splitting_counterexample_all_ranks

end

end SolOvernightFixedDivisor
