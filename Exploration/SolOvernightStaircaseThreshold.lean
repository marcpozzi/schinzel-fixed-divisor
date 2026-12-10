import Exploration.SolOvernightStaircaseNewton
import Exploration.SolOvernightStaircaseWitness
import Exploration.SolOvernightStaircaseSaturation

namespace SolOvernightStaircase

open Polynomial MathDiscovery.PrimitiveBinomFixedDivisor MathDiscovery.PrimePowerShiftStaircase
  MathDiscovery.FrobeniusShiftAnnihilator

noncomputable def weightedPolynomial (d : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∑ j ∈ Finset.range (d+1), C ((d.choose j : ℤ) * c j) * X^j

theorem weighted_coeff (d : ℕ) (c : ℕ → ℤ) (j : ℕ) (hj : j ≤ d) :
    (weightedPolynomial d c).coeff j = (d.choose j : ℤ) * c j := by
  rw [weightedPolynomial, finsetSum_coeff,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro k _ h
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right h.symm, mul_zero]

theorem weighted_natDegree_le (d : ℕ) (c : ℕ → ℤ) :
    (weightedPolynomial d c).natDegree ≤ d := by
  unfold weightedPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

private theorem choose_dvd_shifted_coeff (d : ℕ) (c : ℕ → ℤ) (z : ℤ) (k : ℕ) :
    (d.choose k : ℤ) ∣ ((weightedPolynomial d c).comp (X+C z)).coeff k := by
  unfold weightedPolynomial
  change (d.choose k : ℤ) ∣ (compRingHom (X+C z) _).coeff k
  rw [map_sum, finsetSum_coeff]
  apply Finset.dvd_sum
  intro j hj
  rw [coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hkj : k ≤ j
  · have hmul : (d.choose j : ℤ) * (j.choose k : ℤ) =
        (d.choose k : ℤ) * ((d-k).choose (j-k) : ℤ) := by
      exact_mod_cast Nat.choose_mul hkj
    rw [show (d.choose j : ℤ) * c j * (z^(j-k) * (j.choose k : ℤ)) =
        ((d.choose j : ℤ) * (j.choose k : ℤ)) * (c j * z^(j-k)) by ring, hmul, mul_assoc]
    exact dvd_mul_right _ _
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < k), Nat.cast_zero, mul_zero, mul_zero]
    exact dvd_zero _

private theorem fallingPoly_eq_descPochhammer (d : ℕ) : fallingPoly d = descPochhammer ℤ d := by
  induction d with
  | zero => simp [fallingPoly]
  | succ d ih =>
    rw [descPochhammer_succ_right, ← ih]
    simp only [fallingPoly, Finset.prod_range_succ, C_eq_natCast]

private theorem witness_residue {p d : ℕ} [hp : Fact p.Prime]
    (hg : 0 < nzDigits p (d+1) - 1) :
    d/p + d%p ≡ witnessK p d [MOD p-1] := by
  have hkp : 0 < witnessK p d := by
    by_contra! h
    have hk0 : witnessK p d = 0 := by omega
    have hval := padicValNat_choose_witnessK (p := p) d
    rw [hk0, Nat.choose_zero_right, Nat.padicValNat_def, ← Nat.factorization_def _ hp.out,
      Nat.factorization_one, Finsupp.zero_apply] at hval
    omega
  have hprod : (p-1)*witnessY p d ≤ d := by unfold witnessK at hkp; omega
  have hsum : witnessK p d + (p-1)*witnessY p d = d := by
    unfold witnessK
    omega
  have hdv : (p-1)*witnessY p d ≡ 0 [MOD p-1] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hp1 : p ≡ 1 [MOD p-1] := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p-1))).add_right 1
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by have := hp.out.two_le; omega), zero_add] using hh
  have hd : d ≡ d/p + d%p [MOD p-1] := by
    have hh := (hp1.mul_left (d/p)).add_right (d%p)
    rwa [mul_one, mul_comm (d/p) p, Nat.div_add_mod] at hh
  have hk : d ≡ witnessK p d [MOD p-1] := by
    simpa only [hsum, add_zero] using hdv.add_left (witnessK p d)
  exact hd.symm.trans hk

/-- The actual fixed-divisor optimum reaches the Pólya bound precisely
when the clamping invariant saturates. -/
theorem reaches_polya_iff_saturated {p d s : ℕ} [hp : Fact p.Prime] :
    HasSLevelFixedDivisor p d s (s + padicValNat p d.factorial) ↔
      nzDigits p (d+1) - 1 ≤ s := by
  refine ⟨?_, fun hs => (saturated_fixedDivisor_exact hs).mpr le_rfl⟩
  intro hF
  by_contra! hs
  obtain ⟨c, htop, _, heval⟩ := hF
  let F := weightedPolynomial d c
  let φ := Int.castRingHom (ZMod p)
  let R := d/p
  let t := d%p
  let k := witnessK p d
  let D : (ZMod p)[X] := X^p-X
  have hDt : D.natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have hDm : D.Monic := (monic_X_pow _).sub_of_left (by simpa using hp.out.one_lt)
  have hdt : R*p+t = d := by
    dsimp [R,t]
    rw [mul_comm, Nat.div_add_mod]
  have hdf : padicValNat p d.factorial = d.factorial.factorization p := by
    rw [Nat.padicValNat_def, Nat.factorization_def _ hp.out]
  have hev : ∀ x : ℤ, (p : ℤ)^(s + d.factorial.factorization p) ∣ F.eval x := by
    intro x
    simpa [F, weightedPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← hdf]
      using heval x
  obtain ⟨b, hFG, hb⟩ := exists_ceiling_scaled_newton hp.out F (weighted_natDegree_le d c) hev
  let G : ℤ[X] := ∑ n ∈ Finset.range (d+1), C (b n) * descPochhammer ℤ n
  change F = C ((p:ℤ)^s) * G at hFG
  have hGtop : (G.map φ).coeff d ≠ 0 := by
    intro hz
    have hcz : (p : ℤ) ∣ G.coeff d := by
      rw [coeff_map] at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    apply htop
    have hcd := weighted_coeff d c d le_rfl
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at hcd
    change F.coeff d = c d at hcd
    rw [← hcd, hFG, coeff_C_mul, pow_succ]
    exact mul_dvd_mul_left _ hcz
  have hGdeg : (G.map φ).natDegree = d := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hGtop)
    unfold G
    rw [Polynomial.map_sum]
    apply natDegree_sum_le_of_forall_le
    intro n hn
    rw [Polynomial.map_mul, map_C, descPochhammer_map]
    exact (natDegree_C_mul_le _ _).trans
      (by simpa only [descPochhammer_natDegree] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hDdvd : D^R ∣ G.map φ := by
    unfold G
    rw [Polynomial.map_sum]
    apply Finset.dvd_sum
    intro n hn
    rw [Polynomial.map_mul, map_C, descPochhammer_map]
    by_cases hrn : R*p ≤ n
    · rw [← Nat.add_sub_of_le hrn, ← descPochhammer_mul, descPochhammer_zmod_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · have hbn := hb n (by dsimp [R] at hrn; omega)
      have hzero : φ (b n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbn
      rw [hzero, C_0, zero_mul]
      exact dvd_zero _
  obtain ⟨H, hH⟩ := hDdvd
  have hHne : H ≠ 0 := by
    intro hz
    rw [hH, hz, mul_zero, coeff_zero] at hGtop
    exact hGtop rfl
  have hHd : H.natDegree = t := by
    rw [hH, natDegree_mul ((hDm.pow R).ne_zero) hHne, natDegree_pow, hDt] at hGdeg
    omega
  let H' := C (H.leadingCoeff⁻¹) * H
  have hunit := leadingCoeff_ne_zero.mpr hHne
  have hH'm : H'.Monic := by
    rw [Monic, show H' = C (H.leadingCoeff⁻¹) * H from rfl, leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ hunit
  have hH'd : H'.natDegree = t := by
    dsimp [H']
    rw [natDegree_C_mul (inv_ne_zero hunit), hHd]
  let J := descPochhammer (ZMod p) t
  have hJm : J.Monic := monic_descPochhammer _ _
  have hJd : J.natDegree = t := descPochhammer_natDegree _ _
  have hJ0 : t = p-1 → J.coeff 0 = 0 := by
    intro ht
    rw [coeff_zero_eq_eval_zero, descPochhammer_eval_zero, ite_eq_right]
    have := hp.out.two_le
    omega
  have hcanon : D^R * J = (fallingPoly d).map φ := by
    rw [fallingPoly_eq_descPochhammer, descPochhammer_map]
    conv_rhs => rw [← hdt, ← descPochhammer_mul, descPochhammer_zmod_mul, Nat.cast_mul]
    have hzero : ((p : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← C_eq_natCast, ZMod.natCast_self, map_zero]
    rw [hzero, mul_zero, sub_zero, comp_X]
  have hw : (D^R * J).coeff k ≠ 0 := by
    intro hz
    rw [hcanon, coeff_map] at hz
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hnat := (Int.natCast_dvd).mp hh
    have habs : ((fallingPoly d).coeff k).natAbs = unsignedStirlingFirst d k :=
      signedStirlingFirst_natAbs _ _
    rw [habs] at hnat
    exact not_dvd_unsignedStirlingFirst_witnessK (p := p) d hnat
  obtain ⟨x,hx⟩ := frobenius_witness_survives_translation
    (Nat.mod_lt _ hp.out.pos) (witness_residue (by omega : 0 < nzDigits p (d+1)-1))
    H' J hH'm hJm hH'd hJd hJ0 hw
  apply hx
  have hchoose := padicValNat_choose_witnessK (p := p) d
  have hchfac : (d.choose k).factorization p = nzDigits p (d+1)-1 := by
    rw [Nat.factorization_def _ hp.out, ← Nat.padicValNat_def]
    exact hchoose
  have hk_le : k ≤ d := witnessK_le _ _
  have hch : p^(s+1) ∣ d.choose k :=
    (hp.out.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hk_le)).mpr (by omega)
  have hshift : D.comp (X+C x) = D := by
    dsimp [D]
    rw [sub_comp, pow_comp, X_comp, add_pow_char, ← map_pow, ZMod.pow_card,
      add_sub_add_right_eq_sub]
  let z : ℤ := x.val
  have hzx : φ z = x := by
    dsimp [φ,z]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcd := choose_dvd_shifted_coeff d c z k
  have hdiv : (p:ℤ)^(s+1) ∣ (F.comp (X+C z)).coeff k := by
    exact dvd_trans (by exact_mod_cast hch) hcd
  have hgc : (p:ℤ) ∣ (G.comp (X+C z)).coeff k := by
    rw [hFG, mul_comp, C_comp, coeff_C_mul, pow_succ] at hdiv
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))).mp hdiv
  have hzero : ((G.map φ).comp (X+C x)).coeff k = 0 := by
    rw [← hzx, ← map_C, ← map_X φ, ← Polynomial.map_add, ← map_comp, coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hgc
  rw [hH, mul_comp, pow_comp, hshift] at hzero
  change (D^R * H'.comp (X+C x)).coeff k = 0
  dsimp [H']
  rw [mul_comp, C_comp, ← mul_left_comm, coeff_C_mul, hzero, mul_zero]

/-- Once the Pólya valuation itself is representable, the whole shift-target
ideal reaches its terminal valuation at exactly the stated precision. -/
theorem terminal_target_threshold {p d m : ℕ} [hp : Fact p.Prime]
    (hpos : 0 < padicValNat p d.factorial) (hm : padicValNat p d.factorial < m) :
    (∀ v < m,
      (∃ (A : Finset (ZMod (p^m))) (w : ZMod (p^m) → ZMod (p^m)),
        IsShiftAnnihilator d ((p : ZMod (p^m))^v) A w) ↔
          padicValNat p d.factorial ≤ v) ↔
      nzDigits p (d+1) - 1 ≤ m - padicValNat p d.factorial := by
  let V := padicValNat p d.factorial
  change (∀ v < m, (∃ (A : Finset (ZMod (p^m))) (w : ZMod (p^m) → ZMod (p^m)),
    IsShiftAnnihilator d ((p : ZMod (p^m))^v) A w) ↔ V ≤ v) ↔ nzDigits p (d+1)-1 ≤ m-V
  constructor
  · intro h
    have hv : V-1 < m := by dsimp [V] at hm ⊢; omega
    have hn : ¬ V ≤ V-1 := by dsimp [V] at hpos ⊢; omega
    have hu := fun hex => hn ((h (V-1) hv).mp hex)
    have hdiv := Classical.not_not.mp (fun hno =>
      hu ((exists_shiftAnnihilator_pow_zmod_pow_iff_not_sLevel (p := p) (d := d) hv).mpr hno))
    have hs : m-1-(V-1) = m-V := by dsimp [V] at hpos hm ⊢; omega
    have hmv : m-V+V = m := by dsimp [V] at hm ⊢; omega
    rw [hs, ← hmv] at hdiv
    have hh : HasSLevelFixedDivisor p d (m-V) ((m-V)+V) := by
      simpa only [hmv, Nat.add_sub_cancel_right] using hdiv
    exact reaches_polya_iff_saturated.mp hh
  · intro h v hv
    rw [exists_shiftAnnihilator_pow_zmod_pow_iff_not_sLevel (p := p) (d := d) hv]
    constructor
    · intro hno
      by_contra! hlt
      have hs : nzDigits p (d+1)-1 ≤ m-1-v := by omega
      exact hno ((saturated_fixedDivisor_exact hs).mpr (by change m ≤ (m-1-v)+V; omega))
    · intro hge hbad
      have hpolya := not_hasSLevelFixedDivisor_polya (p := p) (d := d) (s := m-1-v)
      exact hpolya (hasSLevelFixedDivisor_mono_M (by change (m-1-v)+V+1 ≤ m; omega) hbad)

#print axioms reaches_polya_iff_saturated
#print axioms terminal_target_threshold

end SolOvernightStaircase
