import Exploration.SolOvernightPolynomialTranslation
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Multiplicity

namespace SolOvernightFixedDivisor

open MvPolynomial Finset

noncomputable section

def scaleVariables {σ R : Type*} [CommRing R] (q : R) (F : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ e ∈ F.support,monomial e (q^exponentWeight e*F.coeff e)

@[simp] theorem coeff_scaleVariables {σ R : Type*} [CommRing R] (q : R)
    (F : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (scaleVariables q F).coeff e=q^exponentWeight e*F.coeff e := by
  classical
  simp only [scaleVariables,coeff_sum,coeff_monomial]
  rw [sum_eq_single e]
  · simp
  · intro b hb hbe
    simp [hbe]
  · intro h
    simp [notMem_support_iff.1 h]

theorem eval_scaleVariables {σ R : Type*} [CommRing R] (q : R)
    (F : MvPolynomial σ R) (x : σ → R) :
    eval x (scaleVariables q F)=eval (fun i ↦ q*x i) F := by
  classical
  rw [scaleVariables,map_sum,eval_eq]
  refine sum_congr rfl fun e he ↦ ?_
  rw [eval_monomial]
  simp only [Finsupp.prod,exponentWeight,Finsupp.sum,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  ac_rfl

theorem zmod_eval_map_int {σ : Type*} {p : ℕ} (F : MvPolynomial σ ℤ) (x : σ → ℤ) :
    eval (fun i ↦ (x i : ZMod p)) (MvPolynomial.map (Int.castRingHom (ZMod p)) F) =
      (eval x F : ZMod p) := by
  let φ := Int.castRingHom (ZMod p)
  have h : (eval (fun i ↦ φ (x i))).comp (MvPolynomial.map φ) = φ.comp (eval x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ]
  exact RingHom.congr_fun h F

/-- Restriction to a residue box containing a point of multiplicity
(t) costs at most (t) powers of the prime. The normalized
polynomial has residue degree at most the power extracted. -/
theorem restriction_content_bound {σ : Type*} {p : ℕ} [hp : Fact p.Prime]
    (F : MvPolynomial σ ℤ) (a : σ → ℤ)
    (hF : MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0) :
    ∃ b≤pointMultiplicity (MvPolynomial.map (Int.castRingHom (ZMod p)) F) (fun i ↦ (a i : ZMod p)),
      ∃ G : MvPolynomial σ ℤ,
        scaleVariables (p:ℤ) (translate a F)=C ((p:ℤ)^b)*G ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) G≠0 ∧
        (MvPolynomial.map (Int.castRingHom (ZMod p)) G).totalDegree≤b := by
  classical
  let φ := Int.castRingHom (ZMod p)
  let P := MvPolynomial.map φ F
  let A := fun i ↦ φ (a i)
  let H := scaleVariables (p:ℤ) (translate a F)
  have hpz : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  have hτ : translate A P≠0 := by intro he; apply hF; exact translate_injective A (by simpa using he)
  obtain ⟨e,he,het⟩ := exists_coeff_of_lowerDegree hτ
  let t := lowerDegree (translate A P)
  have he' : ¬(p:ℤ)∣(translate a F).coeff e := by
    intro hd
    exact he (by rw [← translate_map φ a F, MvPolynomial.coeff_map]; exact
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd)
  have hmax : ∃ e, ¬(p:ℤ)^(t+1)∣H.coeff e := by
    refine ⟨e,?_⟩
    dsimp only [H]
    rw [coeff_scaleVariables,show exponentWeight e=t from het,pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero t hpz)]
    exact he'
  have hex : ∃ n, ∃ e, ¬(p:ℤ)^(n+1)∣H.coeff e := ⟨t,hmax⟩
  let b := Nat.find hex
  have hb : b≤t := Nat.find_min' hex hmax
  have hbmax : ∃ e, ¬(p:ℤ)^(b+1)∣H.coeff e := Nat.find_spec hex
  have hdiv : C ((p:ℤ)^b)∣H := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    by_cases hz : b=0
    · simp [hz]
    · by_contra hn
      have hlt : b-1<b := by omega
      apply Nat.find_min hex hlt
      exact ⟨k,by rwa [Nat.sub_add_cancel (by omega : 1≤b)]⟩
  obtain ⟨G,hG⟩ := hdiv
  refine ⟨b,hb,G,hG,?_,?_⟩
  · intro hz
    obtain ⟨k,hk⟩ := hbmax
    apply hk
    have hc := congrArg (fun F : MvPolynomial σ (ZMod p) ↦ F.coeff k) hz
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_zero,Pi.zero_apply] at hc
    rw [hG,coeff_C_mul,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc)
  · rw [totalDegree,Finset.sup_le_iff]
    intro k hk
    by_contra hlt
    have hc : (p:ℤ)^(b+1)∣H.coeff k := by
      dsimp only [H]
      rw [coeff_scaleVariables]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by change ¬exponentWeight k≤b at hlt; omega)) _
    rw [hG,coeff_C_mul,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero b hpz)] at hc
    apply (mem_support_iff.1 hk)
    rw [MvPolynomial.coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hc

#print axioms restriction_content_bound

end

end SolOvernightFixedDivisor
