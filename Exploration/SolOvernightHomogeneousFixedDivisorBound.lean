import Exploration.SolOvernightMultiplicityGrid
import Exploration.SolOvernightFixedDivisorDescent
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace SolOvernightFixedDivisor

open MvPolynomial Finset

noncomputable section

attribute [local instance] Classical.decEq

variable {σ : Type*} [Fintype σ] {p : ℕ} [hp : Fact p.Prime]

private theorem exists_affine_small_multiplicity (F : MvPolynomial σ (ZMod p)) (hF : F≠0) :
    ∃ a : σ → ZMod p, pointMultiplicity F a≤F.totalDegree/p := by
  have hg := sum_pointMultiplicity_mul_card_le F hF
  rw [ZMod.card] at hg
  by_contra! h
  let N := p^Fintype.card σ
  have hN : 0<N := pow_pos hp.out.pos _
  have hs : N*(F.totalDegree/p+1)≤∑ a : σ → ZMod p,pointMultiplicity F a := by
    have hle := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset (σ → ZMod p))) ↦
      Nat.succ_le_of_lt (h a))
    simpa [N,Fintype.card_fun] using hle
  have hu := (Nat.mul_le_mul_left p hs).trans hg
  have hd : F.totalDegree < p*(F.totalDegree/p+1) := Nat.lt_mul_div_succ _ hp.out.pos
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hd hN)) (by
    convert hu using 1 <;> ring)

private theorem homogeneous_multiplicity_at_origin (F : MvPolynomial σ (ZMod p)) {d : ℕ}
    (hF : F≠0) (hH : F.IsHomogeneous d) : pointMultiplicity F 0=d := by
  rw [pointMultiplicity,translate_zero]
  obtain ⟨e,he,hweight⟩ := exists_coeff_of_lowerDegree hF
  rw [← hweight]
  simpa [exponentWeight, Finsupp.weight_apply] using hH he

theorem exists_projective_small_multiplicity [Nonempty σ]
    (F : MvPolynomial σ (ZMod p)) {d : ℕ} (hF : F≠0) (hH : F.IsHomogeneous d) :
    ∃ a : σ → ZMod p, a≠0 ∧
      pointMultiplicity F a ≤ d*(p^(Fintype.card σ-1)-1)/(p^Fintype.card σ-1) := by
  let r := Fintype.card σ
  let N := p^r
  let A := p^(r-1)
  let S : Finset (σ → ZMod p) := univ.erase 0
  let k := d*(A-1)/(N-1)
  have hr : 0<r := Fintype.card_pos
  have hp₀ : 0<p := hp.out.pos
  have hA : 0<A := pow_pos hp₀ _
  have hN : N=p*A := by
    change p^r=p*p^(r-1)
    conv_lhs => rw [show r=(r-1)+1 by omega,pow_succ']
  have hN₁ : 1<N := by
    rw [hN]
    have hp₂ := hp.out.two_le
    nlinarith
  have hsCard : S.card=N-1 := by simp [S,N,r,Fintype.card_fun]
  have hsum := sum_pointMultiplicity_mul_card_le F hF
  rw [ZMod.card,hH.totalDegree hF] at hsum
  change p*(∑ a : σ → ZMod p,pointMultiplicity F a)≤d*N at hsum
  have hsum' : p*(∑ a : σ → ZMod p,pointMultiplicity F a)≤p*(d*A) := by
    suffices h : d*N=p*(d*A) by simpa only [h] using hsum
    rw [hN]
    ring
  have htotal := Nat.le_of_mul_le_mul_left hsum' hp₀
  have hzero := homogeneous_multiplicity_at_origin F hF hH
  have hs := Finset.sum_erase_add (univ : Finset (σ → ZMod p)) (pointMultiplicity F)
    (Finset.mem_univ (0 : σ → ZMod p))
  rw [hzero] at hs
  change (∑ a∈S,pointMultiplicity F a)+d=∑ a : σ → ZMod p,pointMultiplicity F a at hs
  have hsmall : (∑ a∈S,pointMultiplicity F a)≤d*(A-1) := by
    have hh : d*A = d*(A-1)+d := by
      conv_lhs => rw [show A=(A-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    rw [← hs, hh] at htotal
    omega
  change ∃ a : σ → ZMod p, a≠0 ∧ pointMultiplicity F a≤k
  by_contra! hn
  have hlarge : (N-1)*(k+1)≤∑ a∈S,pointMultiplicity F a := by
    have hle := Finset.sum_le_sum (fun a (ha : a∈S) ↦
      Nat.succ_le_of_lt (hn a (Finset.ne_of_mem_erase ha)))
    simpa [hsCard] using hle
  have hround : d*(A-1)<(N-1)*(k+1) := Nat.lt_mul_div_succ _ (by omega)
  exact (Nat.not_le_of_gt hround) (hlarge.trans hsmall)

/-- Schinzel's split-form bound also holds for every homogeneous
integral form with at least one coefficient prime to the given prime. -/
theorem homogeneous_fixedDivisor_bound [Nonempty σ]
    (F : MvPolynomial σ ℤ) {d : ℕ} (hH : F.IsHomogeneous d)
    (hF : residuePolynomial (p := p) F≠0) :
    let k := d*(p^(Fintype.card σ-1)-1)/(p^Fintype.card σ-1)
    ∃ x : σ → ℤ, ¬(p:ℤ)^((p*k).factorial.factorization p+1)∣eval x F := by
  have hHr : (residuePolynomial (p := p) F).IsHomogeneous d :=
    hH.map (Int.castRingHom (ZMod p))
  obtain ⟨a,_,ha⟩ := exists_projective_small_multiplicity (residuePolynomial (p := p) F) hF hHr
  exact primitive_residue_fixedDivisor_bound exists_affine_small_multiplicity F hF a ha

#print axioms homogeneous_fixedDivisor_bound

end

end SolOvernightFixedDivisor
