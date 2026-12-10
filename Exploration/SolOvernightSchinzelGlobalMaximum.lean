import Exploration.SolOvernightSchinzelGlobalWitness
import Exploration.SolOvernightSchinzelDegreeFourteenP2
import Exploration.SolOvernightSchinzelDegreeFourteenP3
import Exploration.SolOvernightHomogeneousFixedDivisorBound

namespace SolOvernightFixedDivisor

open MvPolynomial

def schinzelDegreeFourteenExponent (p : ℕ) : ℕ :=
  if p=2 then 9 else if p=3 then 4 else if p=5 then 2
  else if p=7 ∨ p=11 ∨ p=13 then 1 else 0

def schinzelDegreeFourteenSplitExponent (p : ℕ) : ℕ :=
  if p=2 then 8 else schinzelDegreeFourteenExponent p

private theorem schinzelDegreeFourteenUpper_at_large_prime (p : ℕ) (hp : p.Prime)
    (hp2 : p≠2) (hp3 : p≠3) :
    (p*(14*(p^2-1)/(p^3-1))).factorial.factorization p =
      schinzelDegreeFourteenExponent p := by
  let k := 14*(p^2-1)/(p^3-1)
  change (p*k).factorial.factorization p = schinzelDegreeFourteenExponent p
  have hk : k=schinzelDegreeFourteenExponent p ∧ k<p := by
    by_cases h : p<14
    · change 14*(p^2-1)/(p^3-1)=schinzelDegreeFourteenExponent p ∧ 14*(p^2-1)/(p^3-1)<p
      interval_cases p <;> first | contradiction | decide |
        (exfalso; exact (by decide : ¬Nat.Prime _) hp)
    · have hge : 14≤p := by omega
      have h1 : 14*(p^2-1) ≤ p*(p^2-1) := Nat.mul_le_mul_right _ hge
      have h2 : p*(p^2-1)< p^3-1 := by
        have hpow : p*p^2=p^3 := (pow_succ' p 2).symm
        rw [Nat.mul_sub_left_distrib,hpow,Nat.mul_one]
        have hle : p≤p^3 := Nat.le_self_pow (by decide : 3≠0) p
        omega
      have h3 : k=0 := Nat.div_eq_of_lt (h1.trans_lt h2)
      have hp5 : p≠5 := by omega
      have hp7 : p≠7 := by omega
      have hp11 : p≠11 := by omega
      have hp13 : p≠13 := by omega
      simp [h3,schinzelDegreeFourteenExponent,hp2,hp3,hp5,hp7,hp11,hp13,hp.pos]
  rw [Nat.factorization_factorial_mul hp,Nat.factorization_factorial_eq_zero_of_lt hk.2,zero_add,hk.1]

private theorem degreeFourteen_forbidden_on_ternary {p : ℕ} [Fact p.Prime]
    (F : MvPolynomial (Fin 3) ℤ) (hF : F.IsHomogeneous 14)
    (hprim : residuePolynomial (p := p) F≠0) :
    ∃ x : Fin 3 → ℤ, ¬(p:ℤ)^(schinzelDegreeFourteenExponent p+1)∣eval x F := by
  have hzero (hcoeff : ∀ e : Fin 3 →₀ ℕ, (p:ℤ)∣F.coeff e) : False := by
    apply hprim
    ext e
    simp only [residuePolynomial,coeff_map,AddMonoidAlgebra.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hcoeff e)
  by_cases hp2 : p=2
  · subst p
    by_contra! h
    exact hzero (degreeFourteenP2_coefficient_dvd_of_all_values F hF h)
  by_cases hp3 : p=3
  · subst p
    by_contra! h
    exact hzero (degreeFourteenP3_coefficient_dvd_of_all_values F hF h)
  simpa only [Fintype.card_fin, Nat.reduceSubDiff,
    schinzelDegreeFourteenUpper_at_large_prime p (Fact.out : p.Prime) hp2 hp3] using
    homogeneous_fixedDivisor_bound F hF hprim

private theorem degreeFourteen_forbidden_on_any_rank {p n : ℕ} [Fact p.Prime]
    (hn : 3≤n) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous 14)
    (hprim : residuePolynomial (p := p) F≠0) :
    ∃ x : Fin n → ℤ, ¬(p:ℤ)^(schinzelDegreeFourteenExponent p+1)∣eval x F := by
  have hconstraint : 14 < (p^(3+1)-1)/(p-1) :=
    (show 14<2^(3+1)-1 by decide).trans_le
      (binary_projectiveCount_le _ _ (Fact.out : p.Prime).two_le)
  obtain ⟨G,hG,hGp,hdiv,_⟩ := compress_homogeneous_fixedDivisor_rank hn hconstraint F hF hprim
  by_contra! h
  obtain ⟨x,hx⟩ := degreeFourteen_forbidden_on_ternary G hG hGp
  exact hx (hdiv _ h x)

private theorem degreeFourteen_split_forbidden_on_any_rank {p n : ℕ} [Fact p.Prime]
    (hn : 3≤n) (F : MvPolynomial (Fin n) ℤ)
    (hprim : residuePolynomial (p := p) F≠0)
    (hs : ∃ a : Fin 14 → Fin n → ℤ,F=∏ i,rankLinearForm (a i)) :
    ∃ x : Fin n → ℤ, ¬(p:ℤ)^(schinzelDegreeFourteenSplitExponent p+1)∣eval x F := by
  by_cases hp2 : p=2
  · subst p
    exact split_degreeFourteen_fixedDivisor_all_ranks hn F hprim hs
  have hF : F.IsHomogeneous 14 := by
    obtain ⟨a,ha⟩ := hs
    rw [ha]
    simpa using IsHomogeneous.prod Finset.univ (rankLinearForm ∘ a) (fun _ ↦ 1)
      (fun i _ ↦ rankLinearForm_homogeneous (a i))
  simpa only [schinzelDegreeFourteenSplitExponent,ite_eq_right hp2] using
    degreeFourteen_forbidden_on_any_rank hn F hF hprim

private theorem degreeFourteen_prime_power_dvd (p : ℕ) :
    p^schinzelDegreeFourteenExponent p∣1037836800 := by
  by_cases hl : p<14
  · interval_cases p <;> decide
  · have h2 : p≠2 := by omega
    have h3 : p≠3 := by omega
    have h5 : p≠5 := by omega
    have h7 : p≠7 := by omega
    have h11 : p≠11 := by omega
    have h13 : p≠13 := by omega
    simp [schinzelDegreeFourteenExponent,h2,h3,h5,h7,h11,h13]

private theorem degreeFourteen_split_prime_power_dvd (p : ℕ) :
    p^schinzelDegreeFourteenSplitExponent p∣518918400 := by
  by_cases hl : p<14
  · interval_cases p <;> decide
  · have h2 : p≠2 := by omega
    have h3 : p≠3 := by omega
    have h5 : p≠5 := by omega
    have h7 : p≠7 := by omega
    have h11 : p≠11 := by omega
    have h13 : p≠13 := by omega
    simp [schinzelDegreeFourteenSplitExponent,schinzelDegreeFourteenExponent,h2,h3,h5,h7,h11,h13]

private theorem degreeFourteen_fixedDivisor_dvd (n : ℕ) (hn : 3≤n)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous 14)
    (hprim : ordinaryPrimitive F) (M : ℕ)
    (hM : ∀ x : Fin n → ℤ, (M:ℤ)∣eval x F) : M∣1037836800 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  let : Fact p.Prime := ⟨hp⟩
  have hres := (ordinaryPrimitive_iff_residue _).1 hprim p hp
  obtain ⟨x,hx⟩ := degreeFourteen_forbidden_on_any_rank hn F hF hres
  have hke : k≤schinzelDegreeFourteenExponent p := by
    by_contra! he
    have hdk : p^(schinzelDegreeFourteenExponent p+1)∣M :=
      (Nat.pow_dvd_pow _ (by omega)).trans hk
    have hpw : (p:ℤ)^(schinzelDegreeFourteenExponent p+1)∣(M:ℤ) := by exact_mod_cast hdk
    exact hx (hpw.trans (hM x))
  exact (Nat.pow_dvd_pow _ hke).trans (degreeFourteen_prime_power_dvd p)

private theorem degreeFourteen_split_fixedDivisor_dvd (n : ℕ) (hn : 3≤n)
    (F : MvPolynomial (Fin n) ℤ)
    (hprim : ordinaryPrimitive F) (hs : ∃ a : Fin 14 → Fin n → ℤ,F=∏ i,rankLinearForm (a i))
    (M : ℕ) (hM : ∀ x : Fin n → ℤ, (M:ℤ)∣eval x F) : M∣518918400 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  let : Fact p.Prime := ⟨hp⟩
  have hres := (ordinaryPrimitive_iff_residue _).1 hprim p hp
  obtain ⟨x,hx⟩ := degreeFourteen_split_forbidden_on_any_rank hn F hres hs
  have hke : k≤schinzelDegreeFourteenSplitExponent p := by
    by_contra! he
    have hdk : p^(schinzelDegreeFourteenSplitExponent p+1)∣M :=
      (Nat.pow_dvd_pow _ (by omega)).trans hk
    have hpw : (p:ℤ)^(schinzelDegreeFourteenSplitExponent p+1)∣(M:ℤ) := by exact_mod_cast hdk
    exact hx (hpw.trans (hM x))
  exact (Nat.pow_dvd_pow _ hke).trans (degreeFourteen_split_prime_power_dvd p)

private theorem ordinaryPrimitive_rename {σ τ : Type*} (j : σ→τ) (hj : Function.Injective j)
    (F : MvPolynomial σ ℤ) (hF : ordinaryPrimitive F) : ordinaryPrimitive (rename j F) := by
  intro p hp
  obtain ⟨e,he⟩ := hF p hp
  exact ⟨e.mapDomain j,by rwa [coeff_rename_mapDomain _ hj]⟩

theorem rename_rankLinearForm {n : ℕ} (hn : 3≤n) (a : Fin 3→ℤ) :
    rename (Fin.castLE hn) (rankLinearForm a)=
      rankLinearForm (fun j ↦ if h : j.val<3 then a ⟨j.val,h⟩ else 0) := by
  classical
  simp only [rankLinearForm,map_sum,map_mul,rename_C,rename_X]
  let f (j : Fin n) : MvPolynomial (Fin n) ℤ :=
    C (if h : j.val<3 then a ⟨j.val,h⟩ else 0)*X j
  let S := (Finset.univ : Finset (Fin 3)).image (Fin.castLE hn)
  have hsum : ∑ j∈S, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have h : ¬j.val<3 := fun h ↦ hj (Finset.mem_image.2 ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp [f,h]
  change ∑ i : Fin 3, C (a i)*X (Fin.castLE hn i)=∑ j, f j
  rw [← hsum,show S=Finset.univ.image (Fin.castLE hn) from rfl,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    simp [f,i.isLt]
  · intro a _ b _ h
    exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)

/-- A number is attainable as a common fixed divisor in either class
exactly when it divides the displayed maximum. -/
theorem schinzel_degreeFourteen_exact_maxima (n : ℕ) (hn : 3≤n) (M : ℕ) :
    ((∃ F : MvPolynomial (Fin n) ℤ, ordinaryPrimitive F ∧ F.IsHomogeneous 14 ∧
      ∀ x : Fin n → ℤ,(M:ℤ)∣eval x F) ↔ M∣1037836800) ∧
    ((∃ F : MvPolynomial (Fin n) ℤ, ordinaryPrimitive F ∧
      (∃ a : Fin 14 → Fin n → ℤ,F=∏ i,rankLinearForm (a i)) ∧
      ∀ x : Fin n → ℤ,(M:ℤ)∣eval x F) ↔ M∣518918400) := by
  let j : Fin 3→Fin n := Fin.castLE hn
  have hj : Function.Injective j := fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin n ↦ i.val) h)
  constructor
  · constructor
    · rintro ⟨F,hp,hF,hM⟩
      exact degreeFourteen_fixedDivisor_dvd n hn F hF hp M hM
    · intro hM
      refine ⟨rename j schinzelGlobalForm,
        ordinaryPrimitive_rename j hj _ schinzelGlobalForm_ordinaryPrimitive,
        schinzelGlobalForm_homogeneous.rename_isHomogeneous,?_⟩
      intro x
      rw [eval_rename]
      exact (show (M:ℤ)∣1037836800 by exact_mod_cast hM).trans (schinzelGlobalForm_dvd _)
  · constructor
    · rintro ⟨F,hp,hs,hM⟩
      exact degreeFourteen_split_fixedDivisor_dvd n hn F hp hs M hM
    · intro hM
      refine ⟨rename j schinzelGlobalSplitForm,
        ordinaryPrimitive_rename j hj _ schinzelGlobalSplitForm_ordinaryPrimitive,?_,?_⟩
      · refine ⟨fun i k ↦ if h : k.val<3 then schinzelGlobalNormals i ⟨k.val,h⟩ else 0,?_⟩
        simp only [j,schinzelGlobalSplitForm,map_prod,rename_rankLinearForm]
      · intro x
        rw [eval_rename]
        exact (show (M:ℤ)∣518918400 by exact_mod_cast hM).trans (schinzelGlobalSplitForm_dvd _)

#print axioms schinzel_degreeFourteen_exact_maxima

end SolOvernightFixedDivisor
