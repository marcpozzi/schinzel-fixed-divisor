import Exploration.SolOvernightSchinzelDual

namespace SolOvernightFixedDivisor

open MvPolynomial

structure DegreeFourteenEvaluationTerm where
  weight : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def DegreeFourteenEvaluationTerm.sample (t : DegreeFourteenEvaluationTerm) : Fin 3 → ℕ :=
  ![t.x,t.y,t.z]

def naturalCertificateValue (a b c : ℕ) : List DegreeFourteenEvaluationTerm → ℕ
  | [] => 0
  | t::ts => t.weight*(t.x^a*t.y^b*t.z^c)+naturalCertificateValue a b c ts

private theorem certificate_sum {q : ℕ} (e : Fin 3 →₀ ℕ)
    (terms : List DegreeFourteenEvaluationTerm) :
    (∑ j : Fin terms.length, (terms[j.val].weight : ZMod q) *
      ∏ i, (terms[j.val].sample i : ZMod q)^e i) =
      (naturalCertificateValue (e 0) (e 1) (e 2) terms : ZMod q) := by
  induction terms with
  | nil => simp [naturalCertificateValue]
  | cons t ts ih =>
    simp [naturalCertificateValue,Fin.sum_univ_succ,Fin.prod_univ_three,
      DegreeFourteenEvaluationTerm.sample,← ih]

private theorem degreeFourteen_eq (e : Fin 3 →₀ ℕ) (he : e.degree=14) :
    e 0+e 1+e 2=14 := by
  simpa only [Finsupp.degree_eq_sum,Fin.sum_univ_three] using he

private theorem finsupp_eq_triple (e : Fin 3 →₀ ℕ) (a b c : ℕ) :
    e=Finsupp.equivFunOnFinite.symm (![a,b,c] : Fin 3 → ℕ) ↔
    e 0=a ∧ e 1=b ∧ e 2=c := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨ha,hb,hc⟩
    ext i
    fin_cases i <;> simp [ha,hb,hc]

theorem degreeFourteen_coefficient_dvd_of_certificate {p K : ℕ} (hK : K≠0)
    (a b c : ℕ) (terms : List DegreeFourteenEvaluationTerm)
    (checked : ∀ x y z : Fin 15, x.val+y.val+z.val=14 →
      naturalCertificateValue x.val y.val z.val terms % (p*K) =
        if x.val=a ∧ y.val=b ∧ z.val=c then K else 0)
    (F : MvPolynomial (Fin 3) ℤ) (hF : F.IsHomogeneous 14)
    (hvalues : ∀ x : Fin 3 → ℤ, (↑(p*K) : ℤ)∣eval x F) :
    (p : ℤ)∣F.coeff (Finsupp.equivFunOnFinite.symm (![a,b,c] : Fin 3 → ℕ)) := by
  apply coefficient_dvd_of_modular_evaluation_identity hK F hF _
    (fun j : Fin terms.length ↦ terms[j.val].sample) (fun j ↦ terms[j.val].weight) _ hvalues
  intro e he
  rw [certificate_sum]
  have hsum := degreeFourteen_eq e he
  have hNat := checked ⟨e 0,by omega⟩ ⟨e 1,by omega⟩ ⟨e 2,by omega⟩ hsum
  simp only at hNat
  simp only [finsupp_eq_triple]
  have hZ := congrArg (fun n : ℕ ↦ (n : ZMod (p*K))) hNat
  rw [ZMod.natCast_mod] at hZ
  split_ifs at hZ ⊢ <;> simpa using hZ



/-- Coordinate-sorted representatives of the degree-fourteen monomials. -/
def degreeFourteenSortedExponents : Fin 24 → Fin 3 → ℕ :=
  ![![0,0,14],![0,1,13],![0,2,12],![0,3,11],![0,4,10],![0,5,9],
    ![0,6,8],![0,7,7],![1,1,12],![1,2,11],![1,3,10],![1,4,9],
    ![1,5,8],![1,6,7],![2,2,10],![2,3,9],![2,4,8],![2,5,7],
    ![2,6,6],![3,3,8],![3,4,7],![3,5,6],![4,4,6],![4,5,5]]

private def ternaryPermutations : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem degreeFourteen_sorted_cover :
    ∀ a b c : Fin 15, a.val+b.val+c.val=14 →
      ∃ k : Fin 6, ∃ j : Fin 24,
        let u := ![a.val,b.val,c.val] ∘ (ternaryPermutations k).symm
        u 0=degreeFourteenSortedExponents j 0 ∧
        u 1=degreeFourteenSortedExponents j 1 ∧
        u 2=degreeFourteenSortedExponents j 2 := by
  decide

theorem degreeFourteen_all_coefficients_dvd_of_sorted_certificates
    {p K : ℕ} (hK : K≠0)
    (terms : Fin 24 → List DegreeFourteenEvaluationTerm)
    (checked : ∀ i : Fin 24, ∀ x y z : Fin 15, x.val+y.val+z.val=14 →
      naturalCertificateValue x.val y.val z.val (terms i) % (p*K) =
      if x.val=degreeFourteenSortedExponents i 0 ∧ y.val=degreeFourteenSortedExponents i 1 ∧
        z.val=degreeFourteenSortedExponents i 2 then K else 0)
    (F : MvPolynomial (Fin 3) ℤ) (hF : F.IsHomogeneous 14)
    (hvalues : ∀ x : Fin 3 → ℤ, (↑(p*K) : ℤ)∣eval x F) (e : Fin 3 →₀ ℕ) :
    (p : ℤ)∣F.coeff e := by
  by_cases he : e.degree=14
  · have hsum := degreeFourteen_eq e he
    obtain ⟨k,j,hx,hy,hz⟩ := degreeFourteen_sorted_cover
      ⟨e 0,by omega⟩ ⟨e 1,by omega⟩ ⟨e 2,by omega⟩ hsum
    let perm := ternaryPermutations k
    let R := degreeFourteenSortedExponents j
    have hperm (i : Fin 3) : e (perm.symm i)=R i := by
      have heq : (![e 0,e 1,e 2] : Fin 3 → ℕ)=e := by
        funext t
        fin_cases t <;> rfl
      rw [← heq]
      fin_cases i <;> first | exact hx | exact hy | exact hz
    have hs : e.mapDomain perm =
        Finsupp.equivFunOnFinite.symm (![R 0,R 1,R 2] : Fin 3 → ℕ) := by
      apply (finsupp_eq_triple _ _ _ _).2
      simpa only [Finsupp.mapDomain_equiv_apply] using And.intro (hperm 0) ⟨hperm 1,hperm 2⟩
    have hd := degreeFourteen_coefficient_dvd_of_certificate hK _ _ _ (terms j) (checked j)
      (rename perm F) hF.rename_isHomogeneous (fun x ↦ by rw [eval_rename]; exact hvalues _)
    rwa [← hs,coeff_rename_mapDomain _ perm.injective] at hd
  · rw [hF.coeff_eq_zero he]
    exact dvd_zero _

#print axioms degreeFourteen_all_coefficients_dvd_of_sorted_certificates

end SolOvernightFixedDivisor
