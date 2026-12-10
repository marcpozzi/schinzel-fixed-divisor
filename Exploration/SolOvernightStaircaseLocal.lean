import MathDiscovery.PrimePowerShiftStaircase
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.GaloisField

namespace SolOvernightStaircase

open Polynomial

/-- Multiplication by a short polynomial does not mix adjacent exponent blocks. -/
theorem coeff_mul_expand_block {K : Type*} [CommSemiring K] {p i j : ℕ}
    (hp : 0 < p) (hj : j < p) {A B : K[X]} (hA : A.natDegree < p) :
    (A * expand K p B).coeff (i * p + j) = A.coeff j * B.coeff i := by
  rw [coeff_mul]
  trans A.coeff j * (expand K p B).coeff (i * p)
  · apply Finset.sum_eq_single_of_mem (j, i * p)
    · rw [Finset.mem_antidiagonal]; exact Nat.add_comm _ _
    · rintro ⟨v, w⟩ hw hne
      rw [Finset.mem_antidiagonal] at hw
      change A.coeff v * (expand K p B).coeff w = 0
      by_cases hv : v < p
      · rw [coeff_expand hp]
        split_ifs with hdiv
        · have hm := congr_arg (· % p) hw
          simp only [Nat.add_mod, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj,
            Nat.mul_mod_left, Nat.mod_eq_zero_of_dvd hdiv, add_zero, zero_add] at hm
          have hwp : w = i * p := by omega
          exact (hne (Prod.ext hm hwp)).elim
        · rw [mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hA (by omega)), zero_mul]
  · rw [coeff_expand_mul hp]

/-- A zero at a short tail of each Taylor block gives componentwise vanishing.
The diagonal entries are the leading coefficient 1 of `(X+C x)^w`. -/
theorem short_taylor_block_vanishes {K : Type*} [CommRing K] [Nontrivial K]
    {p i t : ℕ} (hp : 0 < p) (ht : t < p) (x : K) (B : ℕ → K[X])
    (hzero : ∀ j ≤ t,
      (∑ w ∈ Finset.range (t + 1), (X + C x) ^ w * expand K p (B w)).coeff
        (i * p + j) = 0) :
    ∀ w ≤ t, (B w).coeff i = 0 := by
  have hmonic (w : ℕ) : ((X + C x) ^ w).Monic := (monic_X_add_C x).pow _
  have hdeg (w : ℕ) : ((X + C x) ^ w).natDegree = w := by
    rw [(monic_X_add_C x).natDegree_pow, natDegree_X_add_C, mul_one]
  have hlin (j : ℕ) (hj : j ≤ t) :
      (∑ w ∈ Finset.range (t + 1), ((X + C x) ^ w).coeff j * (B w).coeff i) = 0 := by
    have hz := hzero j hj
    rw [finsetSum_coeff] at hz
    refine (Finset.sum_congr rfl fun w hw => ?_).trans hz
    rw [Finset.mem_range] at hw
    exact (coeff_mul_expand_block hp (by omega) (by rw [hdeg]; omega)).symm
  have whole (w : ℕ) (hw : w ≤ t) : ∀ z, w ≤ z → z ≤ t → (B z).coeff i = 0 := by
    refine Nat.decreasingInduction (motive := fun w _ => ∀ z, w ≤ z → z ≤ t → (B z).coeff i = 0)
      ?_ ?_ hw
    · intro w hwt ih z hwz hzt
      by_cases hw_eq : w = z
      · subst z
        have hsum := hlin w (by omega)
        rw [Finset.sum_eq_single_of_mem w (Finset.mem_range.mpr (by omega))] at hsum
        · have hlead : ((X + C x) ^ w).coeff w = 1 := by
            simpa only [hdeg w] using (hmonic w).coeff_natDegree
          simpa [hlead] using hsum
        · intro k hk hkw
          rw [Finset.mem_range] at hk
          rcases lt_or_gt_of_ne hkw with hkw | hkw
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hkw), zero_mul]
          · rw [ih k (by omega) (by omega), mul_zero]
      · exact ih z (by omega) hzt
    · intro z htz hzt
      have hz : z = t := by omega
      subst z
      have hsum := hlin t le_rfl
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr (by omega))] at hsum
      · have hlead : ((X + C x) ^ t).coeff t = 1 := by
          simpa only [hdeg t] using (hmonic t).coeff_natDegree
        simpa [hlead] using hsum
      · intro z hz hzt
        rw [Finset.mem_range] at hz
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), zero_mul]
  exact fun w hw => whole w hw w le_rfl hw

private theorem sub_C_pow_dvd_of_shift {K : Type*} [CommRing K]
    {P : K[X]} {x : K} {a : ℕ} (h : X ^ a ∣ P.comp (X + C x)) :
    (X - C x) ^ a ∣ P := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q.comp (X - C x), ?_⟩
  have hh := congrArg (compRingHom (X - C x)) hQ
  simp only [coe_compRingHom_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel,
    comp_X] at hh
  simpa only [mul_comp, pow_comp, X_comp] using hh

theorem prod_sub_C_eq_frobenius (p : ℕ) [hp : Fact p.Prime] :
    (∏ x : ZMod p, (X - C x : (ZMod p)[X])) = (X ^ p - X : (ZMod p)[X]) := by
  classical
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic := (monic_X_pow _).sub_of_left
    (by simpa using hp.out.one_lt)
  have hs : (X ^ p - X : (ZMod p)[X]).Splits := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card] using
      (Polynomial.splits_X_pow_nat_card_sub_X (K := ZMod p))
  symm
  rw [hs.eq_prod_roots_of_monic hmonic]
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = (Finset.univ : Finset (ZMod p)).val :=
    by simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [hroots]
  rfl

private theorem short_shifted_coeff_vanishes {p t m i : ℕ} [hp : Fact p.Prime]
    (ht : t < p) (hi : i*p+t < m) (P : ℕ → (ZMod p)[X])
    (h : (X ^ p - X : (ZMod p)[X]) ^ m ∣
      ∑ w ∈ Finset.range (t + 1), X ^ w * expand (ZMod p) p (P w))
    (x : ZMod p) :
    ∀ w ≤ t, ((P w).comp (X + C x)).coeff i = 0 := by
  have hshift : ((X + C x) ^ p : (ZMod p)[X]) = X ^ p + C x := by
    rw [add_pow_char, ← map_pow, ZMod.pow_card]
  have hexpand (g : (ZMod p)[X]) :
      (expand (ZMod p) p g).comp (X + C x) =
        expand (ZMod p) p (g.comp (X + C x)) := by
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc, comp_assoc,
      pow_comp, X_comp, add_comp, X_comp, C_comp, hshift]
  have hdvd : (X : (ZMod p)[X]) ^ m ∣
      (∑ z ∈ Finset.range (t + 1),
        X ^ z * expand (ZMod p) p (P z)).comp (X + C x) := by
    obtain ⟨U, hU⟩ := h
    rw [hU, mul_comp, pow_comp, sub_comp, pow_comp, X_comp, hshift, add_sub_add_right_eq_sub]
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    exact dvd_sub (dvd_pow_self _ hp.out.ne_zero) (dvd_refl _)
  have hsum : (∑ z ∈ Finset.range (t + 1),
        X ^ z * expand (ZMod p) p (P z)).comp (X + C x) =
      ∑ z ∈ Finset.range (t + 1), (X + C x) ^ z * expand (ZMod p) p ((P z).comp (X + C x)) := by
    change compRingHom (X + C x) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => by
      rw [coe_compRingHom_apply, mul_comp, pow_comp, X_comp, hexpand]
  rw [hsum, X_pow_dvd_iff] at hdvd
  exact short_taylor_block_vanishes hp.out.pos ht x (fun z => (P z).comp (X + C x))
    fun j hj => hdvd _ (by omega)

/-- The first complete Taylor blocks force the same root multiplicity in
each residue class of exponents. -/
theorem short_components_factor {p a t : ℕ} [hp : Fact p.Prime] (ht : t < p)
    (P : ℕ → (ZMod p)[X])
    (h : (X ^ p - X : (ZMod p)[X]) ^ (a*p) ∣
      ∑ w ∈ Finset.range (t + 1), X ^ w * expand (ZMod p) p (P w)) :
    ∀ w ≤ t, (X ^ p - X : (ZMod p)[X]) ^ a ∣ P w := by
  classical
  intro w hw
  rw [← prod_sub_C_eq_frobenius p, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    apply IsCoprime.pow
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))
  · intro x _
    apply sub_C_pow_dvd_of_shift
    rw [X_pow_dvd_iff]
    intro i hi
    have hlt : (i + 1) * p ≤ a*p := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hlt
    exact short_shifted_coeff_vanishes ht (by omega) P h x w hw

/-- For a narrow digit range, multiplying by a full finite-field root block
leaves a forbidden digit when the quotient is too wide. -/
theorem coeff_quotient_zero_of_narrow_support {p a b j : ℕ} [hp : Fact p.Prime]
    (ha : a < p) (hb : b < p - 1) (hj : j ≤ b) (haj : b < a + j)
    (Q : (ZMod p)[X]) (hdeg : Q.natDegree ≤ b)
    (hgap : ∀ k, b < k % p → (((X ^ p - X : (ZMod p)[X]) ^ a) * Q).coeff k = 0) :
    Q.coeff j = 0 := by
  have hp2 := hp.out.two_le
  let r := a - (b + 1 - j)
  have hr : r ≤ a := Nat.sub_le _ _
  have hsum : r + (b + 1 - j) = a := by dsimp [r]; omega
  have hsplit : a + (r * (p - 1) + j) = r * p + (b + 1) := by
    have hrp : r * (p - 1) + r = r * p := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.mul_add, mul_one]
    omega
  have hfact : (((X ^ p - X : (ZMod p)[X]) ^ a) * Q) =
      X ^ a * (Q * expand (ZMod p) (p - 1) ((X - 1) ^ a)) := by
    have hd : (X ^ p - X : (ZMod p)[X]) = X * (X ^ (p - 1) - 1) := by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), mul_one]
    rw [hd, mul_pow, map_pow, map_sub, map_one, expand_X]
    ac_rfl
  have hforbidden : b < (a + (r * (p - 1) + j)) % p := by
    rw [hsplit, mul_comm r p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b + 1 < p)]
    omega
  have hzero := hgap _ hforbidden
  rw [hfact, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
    coeff_mul_expand_block (by omega) (by omega) (hdeg.trans_lt hb)] at hzero
  have hc : (((X - 1 : (ZMod p)[X]) ^ a).coeff r) ≠ 0 := by
    rw [sub_eq_add_neg, ← C_1, ← map_neg, coeff_X_add_C_pow]
    apply mul_ne_zero (pow_ne_zero _ (by simp))
    intro hz
    exact hp.out.coprime_iff_not_dvd.mp (Nat.Prime.coprime_choose_of_lt hp.out ha hr)
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  exact (mul_eq_zero.mp hzero).resolve_right hc

/-- A Lucas-supported three-digit polynomial with too many copies of every
field root must vanish. -/
theorem lucas_supported_three_digit_vanishes {p a b t q : ℕ} [hp : Fact p.Prime]
    (ha : a < p) (hb : b < p) (ht : t < p) (hbq : b - a ≤ q) (hwide : b = p-1 → t ≤ q)
    (P : ℕ → (ZMod p)[X])
    (hd : ∀ w ≤ t, (P w).natDegree ≤ a*p+b)
    (hgap : ∀ w ≤ t, ∀ k, b < k % p → (P w).coeff k = 0)
    (h : (X ^ p - X : (ZMod p)[X]) ^ (a*p+(q+1)) ∣
      ∑ w ∈ Finset.range (t+1), X^w * expand (ZMod p) p (P w)) :
    (∑ w ∈ Finset.range (t+1), X^w * expand (ZMod p) p (P w)) = 0 := by
  classical
  let D : (ZMod p)[X] := X^p-X
  have hdD : D.natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have hmD : D.Monic := (monic_X_pow _).sub_of_left (by simpa using hp.out.one_lt)
  have hmain : D ^ (a*p) ∣ ∑ w ∈ Finset.range (t+1), X^w * expand (ZMod p) p (P w) :=
    dvd_trans (pow_dvd_pow _ (by omega)) h
  have hQ (w : ℕ) : ∃ Q : (ZMod p)[X], w ≤ t → P w = D^a * Q := by
    by_cases hw : w ≤ t
    · obtain ⟨Q,hQ⟩ := short_components_factor ht P hmain w hw
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun hh => (hw hh).elim⟩
  choose Q hrepr using hQ
  have hdegQ (w : ℕ) (hw : w ≤ t) : (Q w).natDegree ≤ b := by
    by_cases hz : Q w = 0
    · simp [hz]
    · have hh := hd w hw
      rw [hrepr w hw, natDegree_mul ((hmD.pow a).ne_zero) hz, natDegree_pow, hdD] at hh
      omega
  let S := ∑ w ∈ Finset.range (t+1), X^w * expand (ZMod p) p (Q w)
  have hDexp : expand (ZMod p) p D = D^p := by
    dsimp [D]
    rw [map_sub, map_pow, expand_X, sub_pow_char]
  have hfactor : (∑ w ∈ Finset.range (t+1), X^w * expand (ZMod p) p (P w)) =
      D^(a*p) * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hrepr w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)), map_mul, map_pow, hDexp, ← pow_mul,
      mul_comm p a]
    ac_rfl
  rw [hfactor]
  have hS : D^(q+1) ∣ S := by
    change D^(a*p+(q+1)) ∣ _ at h
    rw [pow_add, hfactor] at h
    exact (mul_dvd_mul_iff_left ((hmD.pow _).ne_zero)).mp h
  suffices hzero : S = 0 by rw [hzero, mul_zero]
  by_cases hbn : b < p-1
  · have hsmall (w : ℕ) (hw : w ≤ t) : (Q w).natDegree ≤ b-a := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_cases hjb : j ≤ b
      · apply coeff_quotient_zero_of_narrow_support ha hbn hjb (by omega) _ (hdegQ w hw)
        intro k hk
        rw [← hrepr w hw]
        exact hgap w hw k hk
      · exact coeff_eq_zero_of_natDegree_lt ((hdegQ w hw).trans_lt (by omega))
    have hSdeg : S.natDegree ≤ t + p*(b-a) := by
      dsimp only [S]
      apply natDegree_sum_le_of_forall_le
      intro w hw
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow, natDegree_expand]
      have hwt : w ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      exact Nat.add_le_add hwt (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p (hsmall w hwt))
    by_contra hne
    have hh := natDegree_le_of_dvd hS hne
    rw [natDegree_pow, hdD] at hh
    have hh' := Nat.mul_le_mul_left p hbq
    rw [Nat.add_mul, one_mul] at hh
    rw [mul_comm p q] at hh'
    omega
  · have hb' : b = p-1 := by omega
    have hz (w : ℕ) (hw : w ≤ t) : Q w = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
      · intro x
        have hh := short_shifted_coeff_vanishes (i := 0) ht (by have := hwide hb'; omega)
          Q hS x w hw
        simpa [coeff_zero_eq_eval_zero] using hh
      · rw [ZMod.card]
        exact (hdegQ w hw).trans_lt hb
    dsimp only [S]
    apply Finset.sum_eq_zero
    intro w hw
    rw [hz w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)), map_zero, mul_zero]

#print axioms coeff_mul_expand_block
#print axioms short_taylor_block_vanishes
#print axioms short_components_factor
#print axioms coeff_quotient_zero_of_narrow_support
#print axioms lucas_supported_three_digit_vanishes

end SolOvernightStaircase
