import Exploration.SolOvernightStaircaseLayers

namespace SolOvernightStaircase

open Polynomial Finset

private lemma eval_cast_mod_eq {n : ℕ} (F : ℤ[X]) {x y : ℤ}
    (h : (x : ZMod n) = (y : ZMod n)) :
    ((F.eval x : ℤ) : ZMod n) = ((F.eval y : ℤ) : ZMod n) := by
  let r := Int.castRingHom (ZMod n)
  change r (F.eval x) = r (F.eval y)
  rw [← eval₂_at_apply r x,← eval₂_at_apply r y]
  congr 1

/-- Falling factorial evaluations at arbitrary integers are multiples of
their index factorial. Reduction to a nonnegative representative handles
negative arguments as well. -/
theorem factorial_dvd_descPochhammer_eval (j : ℕ) (x : ℤ) :
    (j.factorial:ℤ)∣(descPochhammer ℤ j).eval x := by
  let n := j.factorial
  let y := (x % (n:ℤ)).toNat
  have hyn : (y:ℤ)=x%(n:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.factorial_ne_zero j))
  have hxy : (x : ZMod n) = ((y:ℤ) : ZMod n) := by
    rw [ZMod.intCast_eq_intCast_iff, hyn]
    change x%(n:ℤ)=(x%(n:ℤ))%(n:ℤ)
    simp
  have hmap := eval_cast_mod_eq (descPochhammer ℤ j) hxy
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose] at hmap
  have hz : (((y.choose j * j.factorial : ℕ) : ℤ) : ZMod n)=0 := by
    push_cast
    rw [show ((j.factorial:ℕ):ZMod n)=0 from ZMod.natCast_self _,mul_zero]
  rw [show (((j.factorial * y.choose j : ℕ) : ℤ) : ZMod n)=0 by
    rwa [mul_comm]] at hmap
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmap

theorem int_pow_dvd_mul_of_sub_factorization {p f M : ℕ} (hp : p.Prime)
    (hf : f≠0) {z : ℤ} :
    (p:ℤ)^M∣(f:ℤ)*z ↔ (p:ℤ)^(M-f.factorization p)∣z := by
  constructor
  · intro h
    by_cases hm : M≤f.factorization p
    · simp [Nat.sub_eq_zero_of_le hm]
    · apply int_pow_dvd_of_factorization_add hp hf
      rwa [Nat.sub_add_cancel (by omega)]
  · intro h
    have hfac : (p:ℤ)^f.factorization p∣(f:ℤ) := by exact_mod_cast Nat.ordProj_dvd f p
    apply dvd_trans (pow_dvd_pow (p:ℤ) (by omega : M≤f.factorization p+(M-f.factorization p)))
    rw [pow_add]
    exact mul_dvd_mul hfac h

/-- An integer unit modulo a prime has an integer inverse modulo
every power of that prime. -/
theorem exists_int_inverse_mod_prime_pow {p : ℕ} (hp : p.Prime) (u : ℤ)
    (hu : ¬(p:ℤ)∣u) (B : ℕ) : ∃ v : ℤ, (p:ℤ)^B∣1-v*u := by
  have hc : (p^B).Coprime u.natAbs := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 (by
    exact fun h ↦ hu (Int.natCast_dvd.2 h)))
  have hcast : IsCoprime ((p:ℤ)^B) u := by
    apply Int.isCoprime_iff_gcd_eq_one.2
    rw [← Nat.cast_pow]
    exact hc
  obtain ⟨a,v,h⟩ := hcast
  exact ⟨v,a,by linarith only [h]⟩

/-- The prime part of a weight is precisely what is needed to solve
a coefficient congruence at any prime-power modulus. -/
theorem exists_weighted_coeff_mod {p n M : ℕ} (hp : p.Prime) (hn : n≠0)
    {z : ℤ} (hz : (p:ℤ)^n.factorization p∣z) :
    ∃ c : ℤ, (p:ℤ)^M∣z-(n:ℤ)*c := by
  let v := n.factorization p
  let w := n / p^v
  have hn' : (p:ℤ)^v*(w:ℤ)=n := by exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n p
  have hwp : ¬(p:ℤ)∣(w:ℤ) := by exact_mod_cast Nat.not_dvd_ordCompl hp hn
  obtain ⟨b,hb⟩ := exists_int_inverse_mod_prime_pow hp (w:ℤ) hwp M
  obtain ⟨z',hz'⟩ := hz
  refine ⟨b*z',?_⟩
  rw [hz',← hn']
  have h : (p:ℤ)^v*z'-(p:ℤ)^v*(w:ℤ)*(b*z') = (1-b*(w:ℤ))*((p:ℤ)^v*z') := by ring
  rw [h]
  exact dvd_mul_of_dvd_left hb _

#print axioms factorial_dvd_descPochhammer_eval
#print axioms int_pow_dvd_mul_of_sub_factorization
#print axioms exists_int_inverse_mod_prime_pow
#print axioms exists_weighted_coeff_mod

end SolOvernightStaircase
