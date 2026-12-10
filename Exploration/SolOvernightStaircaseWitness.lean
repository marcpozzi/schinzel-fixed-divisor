import Exploration.SolOvernightStaircaseLocal

namespace SolOvernightStaircase

open Polynomial

private theorem coeff_mul_residue_zero {K : Type*} [Semiring K]
    {F G : K[X]} {m r t k : ℕ} (hk : r + t ≡ k [MOD m])
    (hF : ∀ i, ¬ r ≡ i [MOD m] → F.coeff i = 0)
    (hG : ∀ j, t ≡ j [MOD m] → G.coeff j = 0) : (F * G).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  change i + j = k at hij
  by_cases hi : r ≡ i [MOD m]
  · have h := hi.add_left_cancel (hij ▸ hk)
    rw [hG _ h, mul_zero]
  · rw [hF _ hi, zero_mul]

private theorem frobenius_power_residue {K : Type*} [CommRing K] {p r k : ℕ}
    (hp : 2 ≤ p) (hk : ¬ r ≡ k [MOD p-1]) :
    (((X ^ p - X : K[X]) ^ r)).coeff k = 0 := by
  have h : (X ^ p - X : K[X]) = X * (X ^ (p - 1) - 1) := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), mul_one]
  rw [h, mul_pow, ← map_one (expand K (p-1)), ← expand_X (R := K) (p-1),
    ← map_sub, ← map_pow, coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_expand (by omega : 0 < p-1)]
    split_ifs with hdiv
    · exfalso
      apply hk
      have hmod : (k-r) % (p-1) = 0 := Nat.mod_eq_zero_of_dvd hdiv
      unfold Nat.ModEq
      conv_rhs => rw [← Nat.add_sub_of_le hle]
      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod]
    · rfl
  · rfl

/-- Translation prevents a quotient of degree below `p` from cancelling a
specified coefficient in every translate of a Frobenius-root factor. -/
theorem frobenius_witness_survives_translation {p R t k : ℕ} [hp : Fact p.Prime]
    (ht : t < p) (hk : R+t ≡ k [MOD p-1])
    (H J : (ZMod p)[X]) (hH : H.Monic) (hJ : J.Monic)
    (hHd : H.natDegree = t) (hJd : J.natDegree = t)
    (hJ0 : t = p-1 → J.coeff 0 = 0)
    (hwitness : (((X ^ p - X : (ZMod p)[X]) ^ R) * J).coeff k ≠ 0) :
    ∃ x : ZMod p, (((X ^ p - X : (ZMod p)[X]) ^ R) * H.comp (X + C x)).coeff k ≠ 0 := by
  let D : (ZMod p)[X] := (X ^ p - X) ^ R
  have hp2 := hp.out.two_le
  by_contra h
  push Not at h
  have hD : ∀ i, ¬ R ≡ i [MOD p-1] → D.coeff i = 0 :=
    fun _ => frobenius_power_residue hp2
  have hmono (x : ZMod p) : (H.comp (X + C x)).Monic := hH.comp (monic_X_add_C x) (by simp)
  have hdeg (x : ZMod p) : (H.comp (X + C x)).natDegree = t := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hHd]
  have hsub (x : ZMod p) (j : ℕ) (hj : t ≤ j) :
      (H.comp (X + C x) - J).coeff j = 0 := by
    rcases eq_or_lt_of_le hj with rfl | hj
    · have h1 := (hmono x).coeff_natDegree
      have h2 := hJ.coeff_natDegree
      rw [hdeg] at h1
      rw [hJd] at h2
      simp only [coeff_sub, h1, h2, sub_self]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rwa [hdeg]),
        coeff_eq_zero_of_natDegree_lt (by rwa [hJd]), sub_zero]
  by_cases hsmall : t < p-1
  · have hz : (D * (H.comp (X + C (0 : ZMod p)) - J)).coeff k = 0 := by
      refine coeff_mul_residue_zero hk hD fun j hj => hsub 0 j ?_
      by_contra! hlt
      unfold Nat.ModEq at hj
      rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (hlt.trans hsmall)] at hj
      omega
    rw [mul_sub, coeff_sub, h 0, zero_sub, neg_eq_zero] at hz
    exact hwitness hz
  · have he : t = p-1 := by omega
    have hconstant (x : ZMod p) :
        (D*J).coeff k + D.coeff k * H.eval x = 0 := by
      have hz : (D * (H.comp (X + C x) - J - C (H.eval x))).coeff k = 0 := by
        refine coeff_mul_residue_zero hk hD fun j hj => ?_
        rcases eq_zero_or_pos j with rfl | hj0
        · simp [coeff_zero_eq_eval_zero, hJ0 he]
        · rw [coeff_sub, coeff_C, ite_eq_right hj0.ne', sub_zero]
          apply hsub
          by_contra! hlt
          unfold Nat.ModEq at hj
          rw [he, Nat.mod_self, Nat.mod_eq_of_lt (he ▸ hlt)] at hj
          omega
      rw [mul_sub, mul_sub, coeff_sub, coeff_sub, coeff_mul_C, h x, zero_sub] at hz
      linear_combination -hz
    have hne : D.coeff k ≠ 0 := by
      intro hz
      exact hwitness (by simpa [hz] using hconstant 0)
    have hev (x : ZMod p) : H.eval x = H.eval 0 := by
      apply mul_left_cancel₀ hne
      linear_combination hconstant x - hconstant 0
    have hconst : H = C (H.eval 0) := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id (fun x => by simp [hev])
      simpa only [hHd, natDegree_C, max_zero, ZMod.card] using ht
    have hbad := congrArg natDegree hconst
    rw [hHd, natDegree_C] at hbad
    omega

#print axioms frobenius_witness_survives_translation

end SolOvernightStaircase
