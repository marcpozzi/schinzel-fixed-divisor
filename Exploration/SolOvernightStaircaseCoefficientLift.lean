import Exploration.SolOvernightStaircaseThreshold

namespace SolOvernightStaircase

open Polynomial MathDiscovery.PrimePowerShiftStaircase

private theorem coefficient_congruence {p B M : ℕ} {u : ℤ} (hp : Nat.Prime p)
    (hB : B ≠ 0) (hu : (p : ℤ)^(B.factorization p) ∣ u) :
    ∃ c : ℤ, (p : ℤ)^M ∣ (B : ℤ)*c-u := by
  let j := B.factorization p
  have hpj : p^j ∣ B := (hp.pow_dvd_iff_le_factorization hB).mpr le_rfl
  obtain ⟨b,hb⟩ := hpj
  obtain ⟨a,ha⟩ := hu
  have hbnd : ¬ p ∣ b := by
    intro hdvd
    have hbad : p^(j+1) ∣ B := by rw [hb,pow_succ]; exact Nat.mul_dvd_mul_left _ hdvd
    have hle := (hp.pow_dvd_iff_le_factorization hB).mp hbad
    change j+1 ≤ j at hle
    omega
  let v := Nat.gcdA b (p^M)
  let w := Nat.gcdB b (p^M)
  have hcop : b.Coprime (p^M) := (hp.coprime_iff_not_dvd.mpr hbnd).symm.pow_right _
  have hbez : (b:ℤ)*v + (p:ℤ)^M*w = 1 := by
    have hh := Nat.gcd_eq_gcd_ab b (p^M)
    rw [hcop.gcd_eq_one] at hh
    simpa [v,w] using hh.symm
  have hbz : (B : ℤ) = (p : ℤ)^j*(b : ℤ) := by exact_mod_cast hb
  refine ⟨v*a, -((p : ℤ)^j*w*a), ?_⟩
  rw [hbz,ha]
  linear_combination ((p : ℤ)^j*a)*hbez

/-- A monic integer polynomial whose scaled coefficients meet the
(p)-parts of the binomial weights yields a witness at the prescribed level. -/
theorem lower_of_monic_pow_scaled_coeff {p d M s : ℕ} [hp : Fact p.Prime]
    (G : ℤ[X]) (hm : G.Monic) (hd : G.natDegree = d)
    (hval : ∀ x : ℤ, (p : ℤ)^M ∣ ((p : ℤ)^s)*G.eval x)
    (hweight : ∀ k ≤ d, (p : ℤ)^((d.choose k).factorization p) ∣ ((p : ℤ)^s)*G.coeff k) :
    HasSLevelFixedDivisor p d s M := by
  have hterm (k : ℕ) : ∃ c : ℤ, k ≤ d →
      (p : ℤ)^M ∣ (d.choose k : ℤ)*c-((p : ℤ)^s)*G.coeff k := by
    by_cases hk : k ≤ d
    · obtain ⟨u,hu⟩ := coefficient_congruence hp.out (Nat.choose_ne_zero hk) (hweight k hk)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hh => (hk hh).elim⟩
  choose c hc using hterm
  let c' := Function.update c d ((p : ℤ)^s)
  have hc'd : c' d = (p : ℤ)^s := Function.update_self _ _ _
  refine ⟨c', ?_, by rw [hc'd], ?_⟩
  · rw [hc'd,pow_succ]
    intro h
    have hp0 : (p:ℤ)^s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have hp1 : (p:ℤ) ∣ 1 :=
      (mul_dvd_mul_iff_left hp0).1 (by simpa only [mul_one] using h)
    exact hp.out.not_dvd_one (by exact_mod_cast hp1)
  · intro x
    let F := weightedPolynomial d c'
    have hdiff : C ((p : ℤ)^M) ∣ F-C ((p : ℤ)^s)*G := by
      rw [C_dvd_iff_dvd_coeff]
      intro k
      rw [coeff_sub,coeff_C_mul]
      by_cases hk : k ≤ d
      · change (p : ℤ)^M ∣ (weightedPolynomial d c').coeff k-((p : ℤ)^s)*G.coeff k
        rw [weighted_coeff _ _ _ hk]
        by_cases hd' : k = d
        · subst k
          have hh := hm.coeff_natDegree
          rw [hd] at hh
          simp [hc'd,hh]
        · dsimp [c']
          rw [Function.update_of_ne hd']
          exact hc k hk
      · have hF : F.natDegree ≤ d := weighted_natDegree_le _ _
        rw [coeff_eq_zero_of_natDegree_lt (hF.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k), mul_zero, sub_zero]
        exact dvd_zero _
    obtain ⟨Q,hQ⟩ := hdiff
    have hh := congrArg (eval x) hQ
    rw [eval_sub,eval_mul,eval_C,eval_mul,eval_C] at hh
    have hx : (p : ℤ)^M ∣ F.eval x - ((p : ℤ)^s)*G.eval x := ⟨Q.eval x,hh⟩
    have hv := dvd_add hx (hval x)
    rw [sub_add_cancel] at hv
    simpa [F, weightedPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using hv

/-- Level-one form of the general coefficient-lifting criterion. -/
theorem lower_of_monic_scaled_coeff {p d M : ℕ} [hp : Fact p.Prime]
    (G : ℤ[X]) (hm : G.Monic) (hd : G.natDegree = d)
    (hval : ∀ x : ℤ, (p : ℤ)^M ∣ (p : ℤ)*G.eval x)
    (hweight : ∀ k ≤ d, (p : ℤ)^((d.choose k).factorization p) ∣ (p : ℤ)*G.coeff k) :
    HasSLevelFixedDivisor p d 1 M := by
  apply lower_of_monic_pow_scaled_coeff G hm hd <;> simp only [pow_one]
  · exact hval
  · exact hweight

#print axioms lower_of_monic_pow_scaled_coeff
#print axioms lower_of_monic_scaled_coeff

end SolOvernightStaircase
