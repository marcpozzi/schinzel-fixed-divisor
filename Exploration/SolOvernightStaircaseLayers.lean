import Exploration.SolOvernightStaircaseThreshold
import Exploration.SolOvernightStaircaseCoefficientLift

namespace SolOvernightStaircase

open Polynomial
open MathDiscovery.PrimePowerShiftPrecision MathDiscovery.PrimePowerShiftStaircase

private lemma map_dvd_root_product {p r d : ℕ} [hp : Fact p.Prime] (G : ℤ[X])
    (hdeg : G.natDegree≤d)
    (hval : ∀ x : ℤ, (p:ℤ)^(1+(r*p).factorial.factorization p) ∣ G.eval x) :
    ((X^p-X : (ZMod p)[X])^(r+1)) ∣ G.map (Int.castRingHom (ZMod p)) := by
  obtain ⟨A,B,hG⟩ := exists_newton_root_split hp.out G hdeg hval
  have hp0 : (Int.castRingHom (ZMod p)) (p:ℤ) = 0 := by
    change ((p:ℤ):ZMod p)=0
    exact_mod_cast ZMod.natCast_self p
  rw [hG, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    pow_one, map_C, hp0, C_0, zero_mul, zero_add,
    descPochhammer_map,descPochhammer_zmod_mul]
  exact dvd_mul_right _ _

/-- Residue-field support certificates below `s` force coefficientwise
division by `p^s` and leave a polynomial with unit top coefficient. -/
theorem exists_scaled_polynomial_of_residue_field_layers {p d r s : ℕ} [hp : Fact p.Prime]
    (hstrip : ∀ v<s, ∀ G : (ZMod p)[X], G.natDegree≤d →
      (X^p-X)^(r+1) ∣ G →
      (∀ k≤d, v < (d.choose k).factorization p → G.coeff k=0) → G=0)
    (hfixed : HasSLevelFixedDivisor p d s (s+1+(r*p).factorial.factorization p)) :
    ∃ G : ℤ[X], G.natDegree≤d ∧ (¬ (p:ℤ)∣G.coeff d) ∧
      (∀ x : ℤ, (p:ℤ)^(1+(r*p).factorial.factorization p) ∣ G.eval x) ∧
      (∀ k≤d, ∀ t : ℕ, s+t≤(d.choose k).factorization p → (p:ℤ)^t∣G.coeff k) := by
  obtain ⟨c,hlead,_,heval⟩ := hfixed
  let F := weightedPolynomial d c
  let V := (r*p).factorial.factorization p
  let φ := Int.castRingHom (ZMod p)
  have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hFd : F.natDegree≤d := weighted_natDegree_le d c
  have hFtop : F.coeff d=c d := by
    simpa [F,Nat.choose_self] using weighted_coeff d c d le_rfl
  have hFe (x : ℤ) : (p:ℤ)^(s+1+V) ∣ F.eval x := by
    simpa [F,weightedPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
      using heval x
  have hpull (v : ℕ) (hv : v≤s) (G : ℤ[X]) (hG : F=C ((p:ℤ)^v)*G) :
      (G.map φ).natDegree≤d ∧ (X^p-X)^(r+1) ∣ G.map φ ∧
        (∀ k≤d, v < (d.choose k).factorization p → (G.map φ).coeff k=0) := by
    have hdim : G.natDegree≤d := by
      rwa [hG,natDegree_C_mul (pow_ne_zero _ hpz)] at hFd
    have hval (x : ℤ) : (p:ℤ)^(1+V) ∣ G.eval x := by
      have h := hFe x
      rw [hG,eval_mul,eval_C] at h
      have hdiv := dvd_trans (pow_dvd_pow (p:ℤ) (show v+(1+V)≤s+1+V by omega)) h
      rw [pow_add] at hdiv
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hpz)).1 hdiv
    refine ⟨natDegree_map_le.trans hdim, map_dvd_root_product G hdim hval,?_⟩
    intro k hk hlt
    have hn : p^(v+1) ∣ d.choose k :=
      (hp.out.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hk)).2 (by omega)
    have hFc : (p:ℤ)^(v+1) ∣ F.coeff k := by
      change (p:ℤ)^(v+1) ∣ (weightedPolynomial d c).coeff k
      rw [weighted_coeff _ _ _ hk]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hn) _
    rw [hG,coeff_C_mul,pow_succ] at hFc
    have hc := (mul_dvd_mul_iff_left (pow_ne_zero v hpz)).1 hFc
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hc
  have hstep (v : ℕ) (hv : v≤s) : ∃ G : ℤ[X], F=C ((p:ℤ)^v)*G := by
    induction v with
    | zero => exact ⟨F,by simp⟩
    | succ v ih =>
      obtain ⟨G,hG⟩ := ih (by omega)
      obtain ⟨hd,hdiv,hsupp⟩ := hpull v (by omega) G hG
      have hz : G.map φ=0 := hstrip v (by omega) _ hd hdiv hsupp
      have hC : C (p:ℤ) ∣ G := by
        rw [C_dvd_iff_dvd_coeff]
        intro k
        have hh := congrArg (fun H : (ZMod p)[X] => H.coeff k) hz
        rw [coeff_map,coeff_zero] at hh
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hh
      obtain ⟨H,hH⟩ := hC
      refine ⟨H,?_⟩
      rw [hG,hH,pow_succ,C_mul,mul_assoc]
  obtain ⟨G,hG⟩ := hstep s le_rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rwa [hG,natDegree_C_mul (pow_ne_zero _ hpz)] at hFd
  · intro hCd
    apply hlead
    rw [← hFtop,hG,coeff_C_mul,pow_succ]
    exact mul_dvd_mul_left _ hCd
  · intro x
    have h := hFe x
    rw [hG,eval_mul,eval_C,add_assoc,pow_add] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hpz)).1 h
  · intro k hk t ht
    have hn : p^(s+t)∣d.choose k :=
      (hp.out.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hk)).2 ht
    have hFc : (p:ℤ)^(s+t) ∣ F.coeff k := by
      change (p:ℤ)^(s+t) ∣ (weightedPolynomial d c).coeff k
      rw [weighted_coeff _ _ _ hk]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hn) _
    rw [hG,coeff_C_mul,pow_add] at hFc
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hpz)).1 hFc

/-- A residue-field support certificate at each level suffices for an
arbitrary-level upper bound on the original binomial fixed divisor. -/
theorem upper_of_residue_field_layers {p d r s : ℕ} [hp : Fact p.Prime]
    (hstrip : ∀ v<s, ∀ G : (ZMod p)[X], G.natDegree≤d →
      (X^p-X)^(r+1) ∣ G →
      (∀ k≤d, v < (d.choose k).factorization p → G.coeff k=0) → G=0)
    (htop : ∀ G : (ZMod p)[X], G.natDegree≤d →
      (X^p-X)^(r+1) ∣ G →
      (∀ k≤d, s < (d.choose k).factorization p → G.coeff k=0) → G.coeff d=0) :
    ¬ HasSLevelFixedDivisor p d s (s+1+(r*p).factorial.factorization p) := by
  intro hfixed
  obtain ⟨G,hdeg,hunit,hval,hsupp⟩ := exists_scaled_polynomial_of_residue_field_layers hstrip hfixed
  let φ := Int.castRingHom (ZMod p)
  have hz := htop (G.map φ) (natDegree_map_le.trans hdeg) (map_dvd_root_product G hdeg hval)
    (fun k hk ht => by
      rw [coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa using hsupp k hk 1 ht))
  rw [coeff_map] at hz
  exact hunit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)

#print axioms exists_scaled_polynomial_of_residue_field_layers
#print axioms upper_of_residue_field_layers

end SolOvernightStaircase
