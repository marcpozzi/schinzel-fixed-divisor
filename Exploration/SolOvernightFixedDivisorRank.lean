import Exploration.SolOvernightFixedDivisorDescent
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log

namespace SolOvernightFixedDivisor

open MvPolynomial
open scoped LinearAlgebra.Projectivization Polynomial Function

noncomputable section

variable {R K : Type*} [CommRing R] [Field K]

def rankLinearForm {n : ℕ} (a : Fin n → R) : MvPolynomial (Fin n) R :=
  ∑ i, C (a i) * X i

@[simp] theorem coeff_rankLinearForm {n : ℕ} (a : Fin n → R) (i : Fin n) :
    (rankLinearForm a).coeff (Finsupp.single i 1) = a i := by
  classical
  simp only [rankLinearForm, coeff_sum, coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Finsupp.single_left_inj one_ne_zero,hj]
  · simp

theorem rankLinearForm_homogeneous {n : ℕ} (a : Fin n → R) :
    (rankLinearForm a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ ↦ isHomogeneous_C_mul_X _ i)

private theorem rankLinearForm_ne_zero {n : ℕ} {a : Fin n → R} (ha : a ≠ 0) :
    rankLinearForm a ≠ 0 := by
  intro h
  apply ha
  funext i
  simpa using congrArg (fun F : MvPolynomial (Fin n) R ↦ F.coeff (Finsupp.single i 1)) h

private theorem rankLinearForm_irreducible {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) :
    Irreducible (rankLinearForm a) := by
  apply irreducible_of_totalDegree_eq_one ((rankLinearForm_homogeneous a).totalDegree
    (rankLinearForm_ne_zero ha))
  intro x hx
  by_contra hu
  have hx0 : x=0 := by simpa using hu
  obtain ⟨e,he⟩ := exists_coeff_ne_zero (rankLinearForm_ne_zero ha)
  exact he (by simpa [hx0] using hx e)

private theorem projective_eq_of_dvd {n : ℕ} (a b : ℙ K (Fin n → K))
    (h : rankLinearForm a.rep ∣ rankLinearForm b.rep) : a = b := by
  obtain ⟨G,hG⟩ := h
  have hb := rankLinearForm_ne_zero b.rep_ne_zero
  have ha := rankLinearForm_ne_zero a.rep_ne_zero
  have hG₀ : G≠0 := by
    intro hz
    apply hb
    simp [hG,hz]
  have hdegree := congrArg totalDegree hG
  rw [(rankLinearForm_homogeneous b.rep).totalDegree hb,
    totalDegree_mul_of_isDomain ha hG₀,
    (rankLinearForm_homogeneous a.rep).totalDegree ha] at hdegree
  have hd : G.totalDegree=0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  rw [hd,mul_comm] at hG
  have hrep : b.rep=G.coeff 0 • a.rep := by
    funext i
    simpa [coeff_C_mul,Pi.smul_apply,smul_eq_mul] using
      congrArg (fun F : MvPolynomial (Fin n) K ↦ F.coeff (Finsupp.single i 1)) hG
  symm
  rw [← Projectivization.mk_rep a,← Projectivization.mk_rep b,Projectivization.mk_eq_mk_iff']
  exact ⟨_,hrep.symm⟩

/-- Restrict to the hyperplane obtained by setting the first coordinate
to a fixed linear combination after permuting the coordinates. -/
def rankHyperplaneRestriction {n : ℕ} (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → R)
    (F : MvPolynomial (Fin (n+1)) R) : MvPolynomial (Fin n) R :=
  eval₂Hom C (Fin.cons (rankLinearForm b) X) (rename perm F)

private theorem rankHyperplaneRestriction_eq_eval {n : ℕ} (b : Fin n → R)
    (F : MvPolynomial (Fin (n+1)) R) :
    (finSuccEquiv R n F).eval (rankLinearForm b) =
      eval₂Hom C (Fin.cons (rankLinearForm b) X) F := by
  let e := finSuccEquiv R n
  let E := Polynomial.evalRingHom (rankLinearForm b)
  have h : E.comp e.toRingHom = eval₂Hom C (Fin.cons (rankLinearForm b) X) := by
    apply ringHom_ext
    · intro r
      simp [E,e,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [E,e,finSuccEquiv_X_zero]
      · simp [E,e,finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h F

private theorem rankLinearForm_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin n → R) :
    rename e (rankLinearForm a) = rankLinearForm (a ∘ e.symm) := by
  classical
  simp only [rankLinearForm,map_sum,map_mul,rename_C,rename_X]
  exact Fintype.sum_equiv e _ _ (fun i ↦ by simp)

private theorem finSuccEquiv_rankLinearForm {n : ℕ} (a : Fin (n+1) → R) :
    finSuccEquiv R n (rankLinearForm a) =
      Polynomial.C (C (a 0))*Polynomial.X +
        Polynomial.C (rankLinearForm (a ∘ Fin.succ)) := by
  classical
  have hC (c : R) : finSuccEquiv R n (C c)=Polynomial.C (C c) := by
    simp [finSuccEquiv_apply]
  simp only [rankLinearForm, Fin.sum_univ_succ, map_add, map_mul, map_sum, hC,
    finSuccEquiv_X_zero,finSuccEquiv_X_succ,Function.comp_apply]

private theorem rankLinearForm_dvd_of_all_restrictions {n : ℕ}
    (F : MvPolynomial (Fin (n+1)) K) (a : Fin (n+1) → K) (ha : a≠0)
    (h : ∀ (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → K),
      rankHyperplaneRestriction perm b F=0) : rankLinearForm a ∣ F := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i≠0 := by contrapose! ha; exact funext ha
  let perm := Equiv.swap (0 : Fin (n+1)) i
  let aa := a ∘ perm.symm
  have h0 : aa 0≠0 := by simpa [aa,perm] using hi
  let b : Fin n → K := fun j ↦ - (aa 0)⁻¹ * aa j.succ
  let P := finSuccEquiv K n (rename perm F)
  have hE : P.eval (rankLinearForm b)=0 := by
    change (finSuccEquiv K n (rename perm F)).eval (rankLinearForm b)=0
    rw [rankHyperplaneRestriction_eq_eval]
    exact h perm b
  have hdiv : Polynomial.X-Polynomial.C (rankLinearForm b) ∣ P :=
    Polynomial.dvd_iff_isRoot.2 hE
  have heq : finSuccEquiv K n (rename perm (rankLinearForm a)) =
      Polynomial.C (C (aa 0))*(Polynomial.X-Polynomial.C (rankLinearForm b)) := by
    rw [rankLinearForm_rename,finSuccEquiv_rankLinearForm]
    have hl : C (aa 0)*rankLinearForm b = -rankLinearForm (aa ∘ Fin.succ) := by
      simp only [rankLinearForm, Finset.mul_sum, ← Finset.sum_neg_distrib, b,
        Function.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      have hc : aa 0 * (-(aa 0)⁻¹ * aa j.succ) = -aa j.succ := by
        rw [← mul_assoc,mul_neg,mul_inv_cancel₀ h0,neg_mul,one_mul]
      rw [← mul_assoc, ← map_mul,hc,map_neg,neg_mul]
    rw [mul_sub,← map_mul,hl,map_neg,sub_neg_eq_add]
  have hu : IsUnit (Polynomial.C (C (aa 0)) : (MvPolynomial (Fin n) K)[X]) :=
    ((isUnit_iff_ne_zero.2 h0).map C).map Polynomial.C
  have h' : finSuccEquiv K n (rename perm (rankLinearForm a)) ∣ P := by
    rw [heq]
    exact (associated_unit_mul_left (Polynomial.X-Polynomial.C (rankLinearForm b)) _ hu
      ).dvd_iff_dvd_left.2 hdiv
  let e := (renameEquiv K perm).trans (finSuccEquiv K n)
  change e (rankLinearForm a) ∣ e F at h'
  simpa using map_dvd e.symm h'

theorem exists_nonzero_rankHyperplaneRestriction [Finite K] {n : ℕ}
    (F : MvPolynomial (Fin (n+1)) K) (hF : F≠0)
    (hdegree : F.totalDegree < (Nat.card K^(n+1)-1)/(Nat.card K-1)) :
    ∃ (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → K), rankHyperplaneRestriction perm b F≠0 := by
  classical
  by_contra! h
  let P := ℙ K (Fin (n+1) → K)
  let : Fintype P := Fintype.ofFinite _
  let L : P → MvPolynomial (Fin (n+1)) K := fun a ↦ rankLinearForm a.rep
  have hcop : Pairwise (IsRelPrime on L) := by
    intro a b hab
    exact (rankLinearForm_irreducible a.rep_ne_zero).isRelPrime_iff_not_dvd.2
      (fun hd ↦ hab (projective_eq_of_dvd a b hd))
  have hdvd : (∏ a,L a) ∣ F := by
    apply Fintype.prod_dvd_of_isRelPrime hcop
    intro a
    exact rankLinearForm_dvd_of_all_restrictions F a.rep a.rep_ne_zero h
  have hhom : (∏ a,L a).IsHomogeneous (Fintype.card P) := by
    simpa using IsHomogeneous.prod Finset.univ L (fun _ ↦ 1)
      (fun a _ ↦ rankLinearForm_homogeneous a.rep)
  have hn : (∏ a,L a)≠0 := by
    apply Finset.prod_ne_zero_iff.2
    intro a _
    exact rankLinearForm_ne_zero a.rep_ne_zero
  have hle := totalDegree_le_of_dvd_of_isDomain hdvd hF
  rw [hhom.totalDegree hn,Fintype.card_eq_nat_card,Projectivization.card'',Nat.card_fun,
    Nat.card_fin] at hle
  exact (Nat.not_le_of_gt hdegree) hle

private theorem map_rankLinearForm {S : Type*} [CommRing S] (f : R →+* S)
    {n : ℕ} (b : Fin n → R) :
    map f (rankLinearForm b) = rankLinearForm (f ∘ b) := by
  simp [rankLinearForm,Function.comp_apply]

private theorem map_rankHyperplaneRestriction {S : Type*} [CommRing S]
    {n : ℕ} (f : R →+* S) (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → R)
    (F : MvPolynomial (Fin (n+1)) R) :
    map f (rankHyperplaneRestriction perm b F) =
      rankHyperplaneRestriction perm (f ∘ b) (map f F) := by
  rw [rankHyperplaneRestriction,rankHyperplaneRestriction,map_eval₂Hom,← map_rename,
    eval₂Hom_map_hom]
  congr 1
  apply ringHom_ext
  · intro r
    simp
  · intro i
    cases i using Fin.cases <;> simp [map_rankLinearForm]

private theorem eval_rankHyperplaneRestriction {n : ℕ}
    (perm : Equiv.Perm (Fin (n+1))) (b x : Fin n → R)
    (F : MvPolynomial (Fin (n+1)) R) :
    eval x (rankHyperplaneRestriction perm b F) =
      eval (Fin.cons (eval x (rankLinearForm b)) x ∘ perm) F := by
  rw [rankHyperplaneRestriction,map_eval₂Hom,eval₂Hom_rename]
  change eval₂Hom _ _ F = eval₂Hom _ _ F
  congr 1
  apply ringHom_ext
  · intro r
    simp
  · intro i
    rw [eval₂Hom_X',eval₂Hom_X']
    simp only [Function.comp_apply]
    generalize perm i = j
    cases j using Fin.cases <;> simp

private theorem rankHyperplaneRestriction_homogeneous {n d : ℕ}
    (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → R)
    {F : MvPolynomial (Fin (n+1)) R} (hF : F.IsHomogeneous d) :
    (rankHyperplaneRestriction perm b F).IsHomogeneous d := by
  unfold rankHyperplaneRestriction
  have h := (hF.rename_isHomogeneous (f := perm)).eval₂ C (Fin.cons (rankLinearForm b) X)
    (fun r ↦ isHomogeneous_C _ r) (fun i ↦ by
      cases i using Fin.cases
      · exact rankLinearForm_homogeneous b
      · exact isHomogeneous_X _ _)
  simpa only [← coe_eval₂Hom,one_mul] using h

private theorem rankHyperplaneRestriction_linear {n : ℕ}
    (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → R) (a : Fin (n+1) → R) :
    rankHyperplaneRestriction perm b (rankLinearForm a) =
      rankLinearForm (fun j ↦ a (perm.symm j.succ) + a (perm.symm 0)*b j) := by
  rw [rankHyperplaneRestriction,rankLinearForm_rename]
  simp only [rankLinearForm, Fin.sum_univ_succ, map_add, map_mul, map_sum, eval₂Hom_C,
    eval₂Hom_X',Fin.cons_zero,Fin.cons_succ,Function.comp_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,← map_mul,add_mul,add_comm]

private theorem rankHyperplaneRestriction_split {n d : ℕ}
    (perm : Equiv.Perm (Fin (n+1))) (b : Fin n → R)
    (F : MvPolynomial (Fin (n+1)) R)
    (hs : ∃ a : Fin d → Fin (n+1) → R, F=∏ i,rankLinearForm (a i)) :
    ∃ a : Fin d → Fin n → R, rankHyperplaneRestriction perm b F=∏ i,rankLinearForm (a i) := by
  obtain ⟨a,rfl⟩ := hs
  let c : Fin d → Fin n → R := fun i j ↦ a i (perm.symm j.succ)+a i (perm.symm 0)*b j
  refine ⟨c,?_⟩
  unfold rankHyperplaneRestriction
  simp only [map_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ rankHyperplaneRestriction_linear perm b (a i))

/-- One integral rank reduction preserves primitivity at the specified
prime, fixed divisibility, and splitting when present. -/
theorem rankHyperplaneRestriction_preserves_fixedDivisor {p : ℕ} [Fact p.Prime]
    {n d : ℕ} (F : MvPolynomial (Fin (n+1)) ℤ) (hF : F.IsHomogeneous d)
    (hprim : residuePolynomial (p := p) F≠0)
    (hd : d < (p^(n+1)-1)/(p-1)) :
    ∃ G : MvPolynomial (Fin n) ℤ, G.IsHomogeneous d ∧
      residuePolynomial (p := p) G≠0 ∧
      (∀ M : ℤ, (∀ x, M∣eval x F) → ∀ y, M∣eval y G) ∧
      ((∃ a : Fin d → Fin (n+1) → ℤ, F=∏ i,rankLinearForm (a i)) →
        ∃ a : Fin d → Fin n → ℤ, G=∏ i,rankLinearForm (a i)) := by
  have hh := hF.map (Int.castRingHom (ZMod p))
  have hd' : (residuePolynomial (p := p) F).totalDegree <
      (Nat.card (ZMod p)^(n+1)-1)/(Nat.card (ZMod p)-1) := by
    rw [Nat.card_eq_fintype_card,ZMod.card,residuePolynomial,hh.totalDegree hprim]
    exact hd
  obtain ⟨perm,b,hb⟩ := exists_nonzero_rankHyperplaneRestriction _ hprim hd'
  let bZ : Fin n → ℤ := fun j ↦ (b j).val
  let G := rankHyperplaneRestriction perm bZ F
  have hcast : (Int.castRingHom (ZMod p)) ∘ bZ = b := by funext j; simp [bZ]
  refine ⟨G,rankHyperplaneRestriction_homogeneous perm bZ hF,?_,?_,?_⟩
  · simpa only [G,residuePolynomial,map_rankHyperplaneRestriction,hcast] using hb
  · intro M h y
    change M∣eval y (rankHyperplaneRestriction perm bZ F)
    rw [eval_rankHyperplaneRestriction]
    exact h _
  · exact rankHyperplaneRestriction_split perm bZ F

/-- Local homogeneous fixed-divisor optimization stabilizes once the
degree is below the number of hyperplanes in one rank higher. -/
theorem compress_homogeneous_fixedDivisor_rank {p : ℕ} [Fact p.Prime]
    {r n d : ℕ} (hrn : r≤n) (hd : d < (p^(r+1)-1)/(p-1))
    (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous d)
    (hprim : residuePolynomial (p := p) F≠0) :
    ∃ G : MvPolynomial (Fin r) ℤ, G.IsHomogeneous d ∧
      residuePolynomial (p := p) G≠0 ∧
      (∀ M : ℤ, (∀ x, M∣eval x F) → ∀ y, M∣eval y G) ∧
      ((∃ a : Fin d → Fin n → ℤ, F=∏ i,rankLinearForm (a i)) →
        ∃ a : Fin d → Fin r → ℤ, G=∏ i,rankLinearForm (a i)) := by
  induction n,hrn using Nat.le_induction with
  | base => exact ⟨F,hF,hprim,fun _ h ↦ h,id⟩
  | succ n hr ih =>
    have hp : 0<p := (Fact.out : p.Prime).pos
    have hpow : p^(r+1) ≤ p^(n+1) :=
      Nat.pow_le_pow_right hp (Nat.succ_le_succ hr)
    have hd' := hd.trans_le (Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1))
    obtain ⟨H,hH,hHp,hdiv,hsplit⟩ := rankHyperplaneRestriction_preserves_fixedDivisor F hF hprim hd'
    obtain ⟨G,hG,hGp,hdiv',hsplit'⟩ := ih H hH hHp
    exact ⟨G,hG,hGp,fun M hm ↦ hdiv' M (hdiv M hm),fun hs ↦ hsplit' (hsplit hs)⟩

theorem binary_projectiveCount_le (p n : ℕ) (hp : 2≤p) :
    2^n-1≤(p^n-1)/(p-1) := by
  have htwo : 2^n-1=∑ j∈Finset.range n,2^j := by
    rw [Nat.geomSum_eq (by decide : 2≤2) n]
    simp
  rw [htwo, ← Nat.geomSum_eq hp n]
  exact Finset.sum_le_sum (fun j _ ↦ Nat.pow_le_pow_left hp j)

theorem compress_homogeneous_fixedDivisor_logarithmic_rank {p : ℕ} [Fact p.Prime]
    {n d : ℕ} (hrn : Nat.log2 (d+1)≤n)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous d)
    (hprim : residuePolynomial (p := p) F≠0) :
    let r := Nat.log2 (d+1)
    ∃ G : MvPolynomial (Fin r) ℤ, G.IsHomogeneous d ∧
      residuePolynomial (p := p) G≠0 ∧
      (∀ M : ℤ, (∀ x, M∣eval x F) → ∀ y, M∣eval y G) ∧
      ((∃ a : Fin d → Fin n → ℤ, F=∏ i,rankLinearForm (a i)) →
        ∃ a : Fin d → Fin r → ℤ, G=∏ i,rankLinearForm (a i)) := by
  let r := Nat.log2 (d+1)
  have hd : d+1 < 2^(r+1) := by
    simpa [r,Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) (d+1)
  exact compress_homogeneous_fixedDivisor_rank hrn ((show d<2^(r+1)-1 by omega).trans_le
    (binary_projectiveCount_le p (r+1) (Fact.out : p.Prime).two_le)) F hF hprim

#print axioms compress_homogeneous_fixedDivisor_logarithmic_rank
#print axioms exists_nonzero_rankHyperplaneRestriction
#print axioms compress_homogeneous_fixedDivisor_rank

end

end SolOvernightFixedDivisor
