import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Pure `ZMod p` Mixed-Carry Collapse and Mahler-Span Theorem (All Primes `p ≥ 2`)

This module proves the universal characteristic-`p` cancellation governing the local defect of
our all-prime Schinzel form at every point of `PG(2, p)`:

1. `sum_slope_prod_erase`:
   `∑ i : Option (ZMod p), ℓ i y * ∏ k ∈ univ.erase i, ℓ k z = y.1 * z.2 - y.2 * z.1`.
2. `sum_slope_prod_erase_erase`:
   `∑ i ∈ univ.erase (some t), ℓ i y * ∏ m ∈ (univ.erase (some t)).erase i, ℓ m z =
      (y.1 * z.2 - y.2 * z.1) * (t * z.1 + z.2) ^ (p - 2)`.
3. `carry_choose_mul`:
   `((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose (h - 1) : ZMod p) = 1` for `0 < h < p`.
4. `sum_mixedCarry_quotient`:
   `∑ t : ZMod p, mixedCarry (some t) y * (y.1 * z.2 - y.2 * z.1) * (t * z.1 + z.2) ^ (p - 2) =
      y.1 * y.2 * (z.1 ^ (p - 1) - z.2 ^ (p - 1))`.
5. `local_defect_mem_allowedMahlerSubmodule`:
   For every prime `p ≥ 2`, the local defect function `(r, v) ↦ ∑ i, ℓ i r * ∏_{k ≠ i} (-ℓ k (v - w r) + mixedCarry k r + ψ i k r)`
   lies in the `ZMod p`-span of the 4-digit Mahler basis functions
   `binom(r₁, i₀) * binom(r₂, j₀) * binom(v₁, i₁) * binom(v₂, j₁)` over indices satisfying
   `i₁ + j₁ ≤ p - 2` or (`i₁ + j₁ = p - 1` and `i₀ + j₀ ≤ p`).

Every theorem holds uniformly for ALL primes `p ≥ 2`, including `p = 2`, with no formal
derivatives and no Teichmüller representatives.
-/

namespace MathDiscovery.SchinzelAllPrime

open Finset

section BasicIdentities

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `p + 1` canonical linear forms on `(ZMod p)²` indexed by `Option (ZMod p)`:
`none ↦ x₁`, `some t ↦ t * x₁ + x₂`. -/
def slopeEval (i : Option (ZMod p)) (x : ZMod p × ZMod p) : ZMod p :=
  match i with
  | none => x.1
  | some t => t * x.1 + x.2

/-- The degree-`p` mixed binomial carry of `(t * y₁ + y₂)^p / p`:
`0` for `none`, and `∑_{0 < h < p} (C(p, h) / p) (t * y₁)^h y₂^{p - h}` for `some t`. -/
def mixedCarry (i : Option (ZMod p)) (y : ZMod p × ZMod p) : ZMod p :=
  match i with
  | none => 0
  | some t =>
      ∑ h ∈ Finset.Ioo 0 p,
        ((p.choose h / p : ℕ) : ZMod p) * (t * y.1) ^ h * y.2 ^ (p - h)

/-- Product of all nonzero elements of `ZMod p` equals `-1` (Wilson's theorem, all primes `p ≥ 2`). -/
lemma prod_erase_zero_eq_neg_one :
    (∏ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, u) = (-1 : ZMod p) := by
  have h1 : (∏ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, u) =
      ∏ u : (ZMod p)ˣ, (u : ZMod p) := by
    refine Finset.prod_bij (fun u hu => Units.mk0 u (Finset.ne_of_mem_erase hu)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact congrArg Units.val h
    · intro u _
      exact ⟨(u : ZMod p), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
    · intro u _; rfl
  rw [h1]
  have h := congrArg Units.val (FiniteField.prod_univ_units_id_eq_neg_one (K := ZMod p))
  simpa using h

/-- Power sum over `ZMod p`: for `1 ≤ m ≤ 2p - 3`, `∑ t : ZMod p, t ^ m` is `-1` if `m = p - 1`
and `0` otherwise (valid for all primes `p ≥ 2`). -/
lemma sum_pow_eq_ite {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * p - 3) :
    (∑ t : ZMod p, t ^ m) = if m = p - 1 then (-1 : ZMod p) else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  split_ifs with hm
  · subst hm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    rw [zero_pow (by omega : p - 1 ≠ 0), zero_add]
    have hones : ∀ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, t ^ (p - 1) = (1 : ZMod p) := by
      intro t ht
      exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase ht)
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ p),
          ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left this
    exact hcast
  · have hndvd : ¬ (p - 1) ∣ m := by
      rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · omega
      · simp at hk; exact hm hk
      · have hle : (p - 1) * 2 ≤ m := by rw [hk]; exact Nat.mul_le_mul_left (p - 1) (by omega)
        omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hgm_ne : (g : ZMod p) ^ m ≠ 1 := by
      intro h
      have h' : g ^ m = 1 := by ext; simpa using h
      have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h'
      rw [hord] at hdvd
      exact hndvd hdvd
    have hshift : (g : ZMod p) ^ m * (∑ t : ZMod p, t ^ m) = ∑ t : ZMod p, t ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => (g : ZMod p) * t) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h; exact mul_left_cancel₀ g.ne_zero h
      · intro t _
        refine ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * t, Finset.mem_univ _, ?_⟩
        rw [← mul_assoc, Units.mul_inv, one_mul]
      · intro t _; rw [mul_pow]
    have hzero : ((g : ZMod p) ^ m - 1) * (∑ t : ZMod p, t ^ m) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgm_ne)

/-- Sum of all elements of `ZMod p`: equals `1` if `p = 2` and `0` if `p ≠ 2`. -/
lemma sum_univ_zmod : (∑ t : ZMod p, t) = if p = 2 then (1 : ZMod p) else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases h2 : p = 2
  · subst h2; rfl
  · simp only [h2, ↓reduceIte]
    have h := sum_pow_eq_ite (p := p) (m := 1) le_rfl (by omega)
    have hne : (1 : ℕ) ≠ p - 1 := by omega
    simpa [hne] using h

/-- **Identity 1**: for all primes `p ≥ 2` and all `y, z : (ZMod p)²`,
`∑ i : Option (ZMod p), ℓ i y * ∏ k ∈ univ.erase i, ℓ k z = y₁ z₂ - y₂ z₁`. -/
theorem sum_slope_prod_erase (y z : ZMod p × ZMod p) :
    (∑ i : Option (ZMod p), slopeEval i y * ∏ k ∈ Finset.univ.erase i, slopeEval k z) =
      y.1 * z.2 - y.2 * z.1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hz1 : z.1 = 0
  · -- Case `z.1 = 0`: only `i = none` can survive (every other `i` has `none ∈ univ.erase i`).
    rw [Finset.sum_eq_single (none : Option (ZMod p))]
    · have hprod : (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase none, slopeEval k z) =
          z.2 ^ p := by
        have hbi : (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase none, slopeEval k z) =
            ∏ t : ZMod p, slopeEval (some t) z := by
          refine Finset.prod_bij (fun k hk => Option.get k (Option.isSome_iff_ne_none.mpr
            (Finset.ne_of_mem_erase hk))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            cases k₁ with
            | none => exact absurd rfl (Finset.ne_of_mem_erase hk₁)
            | some t₁ =>
              cases k₂ with
              | none => exact absurd rfl (Finset.ne_of_mem_erase hk₂)
              | some t₂ => exact congrArg some h
          · intro t _; exact ⟨some t, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, rfl⟩
          · intro k hk
            cases k with
            | none => exact absurd rfl (Finset.ne_of_mem_erase hk)
            | some t => rfl
        rw [hbi]
        simp [slopeEval, hz1, ZMod.card]
      rw [hprod, slopeEval, ZMod.pow_card, hz1, mul_zero, sub_zero]
    · intro i _ hi
      have hmem : (none : Option (ZMod p)) ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
      have hzero : (∏ k ∈ Finset.univ.erase i, slopeEval k z) = 0 :=
        Finset.prod_eq_zero hmem (by simp [slopeEval, hz1])
      rw [hzero, mul_zero]
    · simp
  · -- Case `z.1 ≠ 0`: unique vanishing slope is `t₀ = -z.2 * z.1⁻¹`.
    let t₀ : ZMod p := -z.2 * z.1⁻¹
    have ht₀ : slopeEval (some t₀) z = 0 := by
      simp [slopeEval, t₀, mul_assoc, inv_mul_cancel₀ hz1]
    rw [Finset.sum_eq_single (some t₀)]
    · -- Evaluate `∏ k ∈ univ.erase (some t₀), slopeEval k z = -z.1`.
      have hnone_mem : (none : Option (ZMod p)) ∈
          (Finset.univ : Finset (Option (ZMod p))).erase (some t₀) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
      have hprod : (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t₀),
          slopeEval k z) = -z.1 := by
        rw [← Finset.mul_prod_erase _ _ hnone_mem]
        have hbi : (∏ k ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t₀)).erase none,
            slopeEval k z) =
            ∏ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, (u * z.1) := by
          refine Finset.prod_bij (fun k hk =>
            Option.get k (Option.isSome_iff_ne_none.mpr (Finset.ne_of_mem_erase hk)) - t₀)
            ?_ ?_ ?_ ?_
          · intro k hk
            rcases k with _ | t
            · exact absurd rfl (Finset.ne_of_mem_erase hk)
            · have hne : some t ≠ some t₀ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun h => hne (congrArg some h)),
                Finset.mem_univ _⟩
          · intro k₁ hk₁ k₂ hk₂ h
            rcases k₁ with _ | t₁
            · exact absurd rfl (Finset.ne_of_mem_erase hk₁)
            · rcases k₂ with _ | t₂
              · exact absurd rfl (Finset.ne_of_mem_erase hk₂)
              · exact congrArg some (sub_left_inj.mp h)
          · intro u hu
            have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
            refine ⟨some (u + t₀), ?_, by simp⟩
            refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            intro h
            have : u + t₀ = t₀ := Option.some.inj h
            exact hu0 (by linear_combination this)
          · intro k hk
            rcases k with _ | t
            · exact absurd rfl (Finset.ne_of_mem_erase hk)
            · simp only [Option.get_some, slopeEval, sub_mul, t₀]
              have : -(z.2 * z.1⁻¹) * z.1 = -z.2 := by
                rw [neg_mul, mul_assoc, inv_mul_cancel₀ hz1, mul_one]
              rw [neg_mul, this, sub_neg_eq_add]
        rw [hbi, Finset.prod_mul_distrib, prod_erase_zero_eq_neg_one, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
          ZMod.pow_card_sub_one_eq_one hz1, slopeEval]
        ring
      rw [hprod]
      simp only [slopeEval, t₀]
      calc
        (-z.2 * z.1⁻¹ * y.1 + y.2) * -z.1
            = y.1 * z.2 * (z.1⁻¹ * z.1) - y.2 * z.1 := by ring
        _ = y.1 * z.2 - y.2 * z.1 := by rw [inv_mul_cancel₀ hz1, mul_one]
    · intro i _ hi
      have hmem : some t₀ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
      have hzero : (∏ k ∈ Finset.univ.erase i, slopeEval k z) = 0 :=
        Finset.prod_eq_zero hmem ht₀
      rw [hzero, mul_zero]
    · simp

/-- **Identity 2**: for all primes `p ≥ 2`, `t : ZMod p`, and `y, z : (ZMod p)²`,
`∑ i ∈ univ.erase (some t), ℓ i y * ∏ m ∈ (univ.erase (some t)).erase i, ℓ m z =
  (y₁ z₂ - y₂ z₁) * (t z₁ + z₂) ^ (p - 2)`. -/
theorem sum_slope_prod_erase_erase (t : ZMod p) (y z : ZMod p × ZMod p) :
    (∑ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
        slopeEval i y *
          ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
            slopeEval m z) =
      (y.1 * z.2 - y.2 * z.1) * (t * z.1 + z.2) ^ (p - 2) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases ht : t * z.1 + z.2 ≠ 0
  · -- Case `ℓ (some t) z ≠ 0`: multiply both sides by `t * z.1 + z.2` and apply Identity 1!
    apply mul_right_cancel₀ ht
    have hpow : (t * z.1 + z.2) ^ (p - 2) * (t * z.1 + z.2) = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ht
    rw [mul_assoc, hpow, mul_one, Finset.sum_mul]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
        slopeEval i y *
            (∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
              slopeEval m z) * (t * z.1 + z.2) =
          slopeEval i y * ∏ m ∈ Finset.univ.erase i, slopeEval m z := by
      intro i hi
      have hne : some t ≠ i := (Finset.ne_of_mem_erase hi).symm
      have hmem : some t ∈ (Finset.univ : Finset (Option (ZMod p))).erase i :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      have hcomm : ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i =
          ((Finset.univ : Finset (Option (ZMod p))).erase i).erase (some t) :=
        Finset.erase_right_comm
      rw [mul_assoc, mul_comm _ (t * z.1 + z.2), hcomm]
      change slopeEval i y *
          (slopeEval (some t) z *
            ∏ m ∈ (Finset.univ.erase i).erase (some t), slopeEval m z) = _
      congr 1
      exact Finset.mul_prod_erase ((Finset.univ : Finset (Option (ZMod p))).erase i)
        (fun m => slopeEval m z) hmem
    rw [Finset.sum_congr rfl hterm]
    -- Show the missing `i = some t` term in Identity 1 is zero since some `i₀ ≠ some t` kills `z`.
    have hmiss : (∏ m ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
        slopeEval m z) = 0 := by
      by_cases hz1 : z.1 = 0
      · exact Finset.prod_eq_zero (i := (none : Option (ZMod p)))
          (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
          (by simp [slopeEval, hz1])
      · let t₀ : ZMod p := -z.2 * z.1⁻¹
        have ht₀_ne : some t₀ ≠ some t := by
          intro h
          have : t₀ = t := Option.some.inj h
          apply ht
          rw [← this]
          simp [t₀, mul_assoc, inv_mul_cancel₀ hz1]
        exact Finset.prod_eq_zero (i := some t₀)
          (Finset.mem_erase.mpr ⟨ht₀_ne, Finset.mem_univ _⟩)
          (by simp [slopeEval, t₀, mul_assoc, inv_mul_cancel₀ hz1])
    have hfull := sum_slope_prod_erase y z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some t)), hmiss, mul_zero, zero_add] at hfull
    exact hfull
  · -- Case `t * z.1 + z.2 = 0`: split on `z.1 = 0` vs `z.1 ≠ 0`.
    push Not at ht
    by_cases hz1 : z.1 = 0
    · have hz2 : z.2 = 0 := by simpa [hz1] using ht
      have hrhs : (y.1 * z.2 - y.2 * z.1) * (t * z.1 + z.2) ^ (p - 2) = 0 := by
        simp [hz1, hz2]
      rw [hrhs]
      apply Finset.sum_eq_zero
      intro i hi
      have hcard : 0 < (((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i).card := by
        rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_option, ZMod.card]
        omega
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
      have hzm : slopeEval m z = 0 := by cases m <;> simp [slopeEval, hz1, hz2]
      rw [Finset.prod_eq_zero hm hzm, mul_zero]
    · -- `z.1 ≠ 0` and `z.2 = -t * z.1`: every `m ≠ some t` has `slopeEval m z ≠ 0`!
      have hz2 : z.2 = -(t * z.1) := eq_neg_of_add_eq_zero_right ht
      have hne_z : ∀ m ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
          slopeEval m z ≠ 0 := by
        intro m hm
        rcases m with _ | s
        · simpa [slopeEval] using hz1
        · have hst : s ≠ t := fun h => Finset.ne_of_mem_erase hm (congrArg some h)
          simp only [slopeEval, hz2]
          have : s * z.1 + -(t * z.1) = (s - t) * z.1 := by ring
          rw [this]
          exact mul_ne_zero (sub_ne_zero.mpr hst) hz1
      -- Full product over `m ≠ some t` is `-z.1`.
      have hfull_prod : (∏ m ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
          slopeEval m z) = -z.1 := by
        have hnone_mem : (none : Option (ZMod p)) ∈
            (Finset.univ : Finset (Option (ZMod p))).erase (some t) :=
          Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hnone_mem]
        have hbi : (∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase none,
            slopeEval m z) =
            ∏ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, (u * z.1) := by
          refine Finset.prod_bij (fun m hm =>
            Option.get m (Option.isSome_iff_ne_none.mpr (Finset.ne_of_mem_erase hm)) - t)
            ?_ ?_ ?_ ?_
          · intro m hm
            rcases m with _ | s
            · exact absurd rfl (Finset.ne_of_mem_erase hm)
            · have hne : s ≠ t := fun h =>
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm) (congrArg some h)
              exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, Finset.mem_univ _⟩
          · intro m₁ hm₁ m₂ hm₂ h
            rcases m₁ with _ | s₁
            · exact absurd rfl (Finset.ne_of_mem_erase hm₁)
            · rcases m₂ with _ | s₂
              · exact absurd rfl (Finset.ne_of_mem_erase hm₂)
              · exact congrArg some (sub_left_inj.mp h)
          · intro u hu
            have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
            refine ⟨some (u + t), ?_, by simp⟩
            refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            intro h
            have : u + t = t := Option.some.inj h
            exact hu0 (by linear_combination this)
          · intro m hm
            rcases m with _ | s
            · exact absurd rfl (Finset.ne_of_mem_erase hm)
            · simp only [Option.get_some, slopeEval, hz2]; ring
        rw [hbi, Finset.prod_mul_distrib, prod_erase_zero_eq_neg_one, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
          ZMod.pow_card_sub_one_eq_one hz1, slopeEval]
        ring
      -- Rewrite each erased product as `(-z.1) * (slopeEval i z)⁻¹`.
      have hrew : ∀ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
          slopeEval i y *
              (∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
                slopeEval m z) =
            (-z.1) * (slopeEval i y * (slopeEval i z)⁻¹) := by
        intro i hi
        have hmul := Finset.mul_prod_erase
          ((Finset.univ : Finset (Option (ZMod p))).erase (some t)) (fun m => slopeEval m z) hi
        rw [hfull_prod] at hmul
        have hprod_i : (∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
            slopeEval m z) = (-z.1) * (slopeEval i z)⁻¹ := by
          apply mul_left_cancel₀ (hne_z i hi)
          rw [hmul, mul_comm (-z.1), ← mul_assoc, mul_inv_cancel₀ (hne_z i hi), one_mul]
        rw [hprod_i]; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      -- Split `none` from `some s` (`s ≠ t`) and reindex `u = s - t ≠ 0`.
      have hnone_mem : (none : Option (ZMod p)) ∈
          (Finset.univ : Finset (Option (ZMod p))).erase (some t) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hnone_mem]
      have hbi_sum : (∑ i ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase none,
          slopeEval i y * (slopeEval i z)⁻¹) =
          ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            (y.1 * z.1⁻¹ + (t * y.1 + y.2) * z.1⁻¹ * u⁻¹) := by
        refine Finset.sum_bij (fun i hi =>
          Option.get i (Option.isSome_iff_ne_none.mpr (Finset.ne_of_mem_erase hi)) - t)
          ?_ ?_ ?_ ?_
        · intro i hi
          rcases i with _ | s
          · exact absurd rfl (Finset.ne_of_mem_erase hi)
          · have hne : s ≠ t := fun h =>
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi) (congrArg some h)
            exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, Finset.mem_univ _⟩
        · intro i₁ hi₁ i₂ hi₂ h
          rcases i₁ with _ | s₁
          · exact absurd rfl (Finset.ne_of_mem_erase hi₁)
          · rcases i₂ with _ | s₂
            · exact absurd rfl (Finset.ne_of_mem_erase hi₂)
            · exact congrArg some (sub_left_inj.mp h)
        · intro u hu
          have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
          refine ⟨some (u + t), ?_, by simp⟩
          refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          intro h
          have : u + t = t := Option.some.inj h
          exact hu0 (by linear_combination this)
        · intro i hi
          rcases i with _ | s
          · exact absurd rfl (Finset.ne_of_mem_erase hi)
          · have hst : s - t ≠ 0 := sub_ne_zero.mpr (fun h =>
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi) (congrArg some h))
            simp only [Option.get_some, slopeEval, hz2]
            have hden : s * z.1 + -(t * z.1) = (s - t) * z.1 := by ring
            rw [hden, mul_inv]
            calc
              (s * y.1 + y.2) * ((s - t)⁻¹ * z.1⁻¹)
                  = ((s - t) * y.1 + (t * y.1 + y.2)) * ((s - t)⁻¹ * z.1⁻¹) := by ring
              _ = ((s - t) * (s - t)⁻¹) * (y.1 * z.1⁻¹) +
                    (t * y.1 + y.2) * z.1⁻¹ * (s - t)⁻¹ := by ring
              _ = y.1 * z.1⁻¹ + (t * y.1 + y.2) * z.1⁻¹ * (s - t)⁻¹ := by
                    rw [mul_inv_cancel₀ hst, one_mul]
      rw [hbi_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        ← Finset.mul_sum]
      -- `∑ u ≠ 0, u⁻¹ = ∑ u : ZMod p, u`.
      have hinv_sum : (∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, u⁻¹) = ∑ u : ZMod p, u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_add]
        refine Finset.sum_bij (fun u _ => u⁻¹) ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.ne_of_mem_erase hu), Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact inv_injective h
        · intro u hu
          exact ⟨u⁻¹, Finset.mem_erase.mpr
            ⟨inv_ne_zero (Finset.ne_of_mem_erase hu), Finset.mem_univ _⟩, inv_inv u⟩
        · intro _ _; rfl
      rw [hinv_sum, sum_univ_zmod, slopeEval, slopeEval]
      have hpcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
        have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ p),
            ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left this
      rw [nsmul_eq_mul, hpcast]
      -- Simplify `y.1 * z.1⁻¹ + (-1) * (y.1 * z.1⁻¹) = 0`.
      have hcancel : y.1 * z.1⁻¹ + -1 * (y.1 * z.1⁻¹) = 0 := by ring
      rw [← add_assoc, hcancel, zero_add]
      by_cases h2 : p = 2
      · subst h2
        simp only [↓reduceIte, mul_one, tsub_self, pow_zero, hz2]
        have hsimp : (-z.1) * ((t * y.1 + y.2) * z.1⁻¹) = -(t * y.1 + y.2) := by
          calc
            (-z.1) * ((t * y.1 + y.2) * z.1⁻¹) = -(t * y.1 + y.2) * (z.1 * z.1⁻¹) := by ring
            _ = -(t * y.1 + y.2) := by rw [mul_inv_cancel₀ hz1, mul_one]
        rw [hsimp]
        have hz1_eq : z.1 = 1 := by
          have hlt := z.1.val_lt
          have hne0 : z.1.val ≠ 0 := by
            intro hv; apply hz1; rw [← ZMod.natCast_zmod_val z.1, hv]; rfl
          have hv1 : z.1.val = 1 := by omega
          rw [← ZMod.natCast_zmod_val z.1, hv1]; rfl
        rw [hz1_eq]; ring
      · simp [h2, ht, zero_pow (by omega : p - 2 ≠ 0)]

/-- Pascal identity mod `p`: `((p - 1).choose k : ZMod p) = (-1) ^ k` for `k ≤ p - 1`. -/
lemma choose_sub_one_eq_neg_one_pow {k : ℕ} (hk : k ≤ p - 1) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpas : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) := by
      have h := Nat.choose_succ_succ (p - 1) k
      simp only [Nat.succ_eq_add_one] at h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
      exact h.symm
    have hdvd : p ∣ p.choose (k + 1) :=
      Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k) (by omega)
    have h0 : (p.choose (k + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsum : ((p - 1).choose k : ZMod p) + ((p - 1).choose (k + 1) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hpas, h0]
    rw [ih (by omega)] at hsum
    have := eq_neg_of_add_eq_zero_right hsum
    rw [this, pow_succ]; ring

/-- Pascal identity mod `p`: `((p - 2).choose k : ZMod p) = (-1) ^ k * (k + 1)` for `k ≤ p - 2`. -/
lemma choose_sub_two_eq {k : ℕ} (hk : k ≤ p - 2) :
    ((p - 2).choose k : ZMod p) = (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpas : (p - 2).choose k + (p - 2).choose (k + 1) = (p - 1).choose (k + 1) := by
      have h := Nat.choose_succ_succ (p - 2) k
      simp only [Nat.succ_eq_add_one] at h
      have hsub : p - 2 + 1 = p - 1 := by omega
      rw [hsub] at h
      exact h.symm
    have hsum : ((p - 2).choose k : ZMod p) + ((p - 2).choose (k + 1) : ZMod p) =
        (-1 : ZMod p) ^ (k + 1) := by
      rw [← Nat.cast_add, hpas, choose_sub_one_eq_neg_one_pow (by omega)]
    rw [ih (by omega)] at hsum
    have hres : ((p - 2).choose (k + 1) : ZMod p) =
        (-1 : ZMod p) ^ (k + 1) - (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p) :=
      eq_sub_of_add_eq' hsum
    rw [hres, pow_succ]
    push_cast
    ring

/-- **Identity 3**: for every prime `p ≥ 2` and `0 < h < p`,
`((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose (h - 1) : ZMod p) = 1`. -/
theorem carry_choose_mul {h : ℕ} (hh0 : 0 < h) (hhp : h < p) :
    ((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose (h - 1) : ZMod p) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hmul_nat : h * p.choose h = p * (p - 1).choose (h - 1) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose p h
    have h2 := Nat.descFactorial_eq_factorial_mul_choose (p - 1) (h - 1)
    have h3 : p.descFactorial h = p * (p - 1).descFactorial (h - 1) := by
      have hs := Nat.succ_descFactorial_succ (p - 1) (h - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ h)] at hs
    have hfac : h.factorial = h * (h - 1).factorial := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, Nat.factorial_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ h)]
    have hmul : (h - 1).factorial * (h * p.choose h) =
        (h - 1).factorial * (p * (p - 1).choose (h - 1)) := by
      calc
        (h - 1).factorial * (h * p.choose h) = h.factorial * p.choose h := by rw [hfac]; ring
        _ = p.descFactorial h := h1.symm
        _ = p * (p - 1).descFactorial (h - 1) := h3
        _ = p * ((h - 1).factorial * (p - 1).choose (h - 1)) := by rw [h2]
        _ = (h - 1).factorial * (p * (p - 1).choose (h - 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (h - 1)) hmul
  have hdvd : p ∣ p.choose h := Nat.Prime.dvd_choose_self hp.out (by omega) hhp
  have hdiv_nat : h * (p.choose h / p) = (p - 1).choose (h - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.out.pos
    calc
      p * (h * (p.choose h / p)) = h * (p * (p.choose h / p)) := by ring
      _ = h * p.choose h := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (p - 1).choose (h - 1) := hmul_nat
  have hdiv_zmod : (h : ZMod p) * ((p.choose h / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (h - 1) := by
    rw [← Nat.cast_mul, hdiv_nat, choose_sub_one_eq_neg_one_pow (by omega)]
  have hch2 : ((p - 2).choose (h - 1) : ZMod p) = (-1 : ZMod p) ^ (h - 1) * (h : ZMod p) := by
    rw [choose_sub_two_eq (by omega), Nat.sub_add_cancel (by omega : 1 ≤ h)]
  rw [hch2]
  calc
    ((p.choose h / p : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (h - 1) * (h : ZMod p))
        = (-1 : ZMod p) ^ (h - 1) * ((h : ZMod p) * ((p.choose h / p : ℕ) : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ (h - 1) * (-1 : ZMod p) ^ (h - 1) := by rw [hdiv_zmod]
    _ = ((-1 : ZMod p) * (-1 : ZMod p)) ^ (h - 1) := by rw [← mul_pow]
    _ = 1 := by simp

/-- **Identity 4 (Universal Mixed-Carry Collapse)**: for all primes `p ≥ 2` and `y, z : (ZMod p)²`,
`∑ t : ZMod p, mixedCarry (some t) y * (y₁ z₂ - y₂ z₁) * (t z₁ + z₂) ^ (p - 2) =
  y₁ y₂ (z₁ ^ (p - 1) - z₂ ^ (p - 1))`. -/
theorem sum_mixedCarry_quotient (y z : ZMod p × ZMod p) :
    (∑ t : ZMod p,
        mixedCarry (some t) y * (y.1 * z.2 - y.2 * z.1) * (t * z.1 + z.2) ^ (p - 2)) =
      y.1 * y.2 * (z.1 ^ (p - 1) - z.2 ^ (p - 1)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  -- Factor out `(y.1 * z.2 - y.2 * z.1)` from the sum over `t`.
  have hfactor : (∑ t : ZMod p,
      mixedCarry (some t) y * (y.1 * z.2 - y.2 * z.1) * (t * z.1 + z.2) ^ (p - 2)) =
      (y.1 * z.2 - y.2 * z.1) *
        ∑ t : ZMod p, mixedCarry (some t) y * (t * z.1 + z.2) ^ (p - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hfactor]
  -- Evaluate `∑ t, mixedCarry (some t) y * (t * z.1 + z.2)^(p - 2)`.
  have hinner : (∑ t : ZMod p, mixedCarry (some t) y * (t * z.1 + z.2) ^ (p - 2)) =
      -(y.1 * y.2 * ∑ j ∈ Finset.range (p - 1),
          (y.1 * z.2) ^ j * (y.2 * z.1) ^ (p - 2 - j)) := by
    -- Expand `mixedCarry` and `(t * z.1 + z.2)^(p - 2)` via binomial theorem.
    have hexp : ∀ t : ZMod p,
        mixedCarry (some t) y * (t * z.1 + z.2) ^ (p - 2) =
          ∑ h ∈ Finset.Ioo 0 p, ∑ k ∈ Finset.range (p - 1),
            t ^ (h + k) *
              (((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose k : ZMod p) *
                y.1 ^ h * y.2 ^ (p - h) * z.1 ^ k * z.2 ^ (p - 2 - k)) := by
      intro t
      simp only [mixedCarry]
      rw [add_pow, show p - 2 + 1 = p - 1 by omega, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_pow, mul_pow, pow_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ h ∈ Finset.Ioo 0 p, ∑ t : ZMod p, ∑ k ∈ Finset.range (p - 1),
          t ^ (h + k) *
            (((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose k : ZMod p) *
              y.1 ^ h * y.2 ^ (p - h) * z.1 ^ k * z.2 ^ (p - 2 - k))) =
        ∑ h ∈ Finset.Ioo 0 p, ∑ k ∈ Finset.range (p - 1),
          (∑ t : ZMod p, t ^ (h + k)) *
            (((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose k : ZMod p) *
              y.1 ^ h * y.2 ^ (p - h) * z.1 ^ k * z.2 ^ (p - 2 - k)) := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_mul])
    rw [hswap]
    -- Collapse the `k`-sum to the unique index `k = p - 1 - h`.
    have hcoll : ∀ h ∈ Finset.Ioo 0 p,
        (∑ k ∈ Finset.range (p - 1),
          (∑ t : ZMod p, t ^ (h + k)) *
            (((p.choose h / p : ℕ) : ZMod p) * ((p - 2).choose k : ZMod p) *
              y.1 ^ h * y.2 ^ (p - h) * z.1 ^ k * z.2 ^ (p - 2 - k))) =
        -(y.1 ^ h * y.2 ^ (p - h) * z.1 ^ (p - 1 - h) * z.2 ^ (h - 1)) := by
      intro h hh
      obtain ⟨hh0, hhp⟩ := Finset.mem_Ioo.mp hh
      rw [Finset.sum_eq_single (p - 1 - h)]
      · have hhk : h + (p - 1 - h) = p - 1 := by omega
        rw [sum_pow_eq_ite (by omega) (by omega),
          show (if h + (p - 1 - h) = p - 1 then (-1 : ZMod p) else 0) = -1 by simp [hhk]]
        have hsymm : (p - 2).choose (p - 1 - h) = (p - 2).choose (h - 1) := by
          have := Nat.choose_symm (show h - 1 ≤ p - 2 by omega)
          have hsub : p - 2 - (h - 1) = p - 1 - h := by omega
          rw [hsub] at this
          exact this
        rw [hsymm, carry_choose_mul hh0 hhp, one_mul,
          show p - 2 - (p - 1 - h) = h - 1 by omega]
        ring
      · intro k hk hne
        have hklt : k < p - 1 := Finset.mem_range.mp hk
        rw [sum_pow_eq_ite (by omega) (by omega)]
        split_ifs with h'
        · omega
        · rw [zero_mul]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    rw [Finset.sum_congr rfl hcoll, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    -- Reindex `h ∈ Ioo 0 p` by `j = h - 1 ∈ range (p - 1)`.
    refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨hh0, hhp⟩ := Finset.mem_Ioo.mp hh
      exact Finset.mem_range.mpr (by omega)
    · intro h₁ hh₁ h₂ hh₂ h
      obtain ⟨h10, _⟩ := Finset.mem_Ioo.mp hh₁
      obtain ⟨h20, _⟩ := Finset.mem_Ioo.mp hh₂
      omega
    · intro j hj
      have hjlt : j < p - 1 := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh
      obtain ⟨hh0, hhp⟩ := Finset.mem_Ioo.mp hh
      rw [mul_pow, mul_pow, show p - 2 - (h - 1) = p - 1 - h by omega]
      have hy1 : y.1 ^ h = y.1 * y.1 ^ (h - 1) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, mul_comm]
      have hy2 : y.2 ^ (p - h) = y.2 * y.2 ^ (p - 1 - h) := by
        conv_lhs => rw [show p - h = (p - 1 - h) + 1 by omega, pow_succ, mul_comm]
      rw [hy1, hy2]
      ring
  rw [hinner]
  -- Apply the telescoping geometric sum `geom_sum₂_mul`:
  -- `(a - b) * ∑ j ∈ range n, a^j * b^(n - 1 - j) = a^n - b^n`.
  have hgeom : (y.1 * z.2 - y.2 * z.1) *
      (∑ j ∈ Finset.range (p - 1), (y.1 * z.2) ^ j * (y.2 * z.1) ^ (p - 2 - j)) =
      (y.1 * z.2) ^ (p - 1) - (y.2 * z.1) ^ (p - 1) := by
    have h := geom_sum₂_mul (y.1 * z.2) (y.2 * z.1) (p - 1)
    rw [mul_comm] at h
    convert h using 2
  calc
    (y.1 * z.2 - y.2 * z.1) *
        -(y.1 * y.2 *
          ∑ j ∈ Finset.range (p - 1), (y.1 * z.2) ^ j * (y.2 * z.1) ^ (p - 2 - j))
        = -(y.1 * y.2 * ((y.1 * z.2 - y.2 * z.1) *
            ∑ j ∈ Finset.range (p - 1), (y.1 * z.2) ^ j * (y.2 * z.1) ^ (p - 2 - j))) := by ring
    _ = -(y.1 * y.2 * ((y.1 * z.2) ^ (p - 1) - (y.2 * z.1) ^ (p - 1))) := by rw [hgeom]
    _ = y.1 * y.2 ^ p * z.1 ^ (p - 1) - y.1 ^ p * y.2 * z.2 ^ (p - 1) := by
          rw [mul_pow, mul_pow]
          have hp1 : ∀ a : ZMod p, a * a ^ (p - 1) = a ^ p := fun a => by
            calc
              a * a ^ (p - 1) = a ^ ((p - 1) + 1) := (pow_succ' a (p - 1)).symm
              _ = a ^ p := congrArg (a ^ ·) (by omega)
          calc
            -(y.1 * y.2 * (y.1 ^ (p - 1) * z.2 ^ (p - 1) - y.2 ^ (p - 1) * z.1 ^ (p - 1)))
                = y.1 * (y.2 * y.2 ^ (p - 1)) * z.1 ^ (p - 1) -
                    (y.1 * y.1 ^ (p - 1)) * y.2 * z.2 ^ (p - 1) := by ring
            _ = y.1 * y.2 ^ p * z.1 ^ (p - 1) - y.1 ^ p * y.2 * z.2 ^ (p - 1) := by
                  rw [hp1 y.1, hp1 y.2]
    _ = y.1 * y.2 * (z.1 ^ (p - 1) - z.2 ^ (p - 1)) := by
          rw [ZMod.pow_card y.1, ZMod.pow_card y.2]; ring

end BasicIdentities

section MahlerSpan

variable {p : ℕ} [hp : Fact p.Prime]

/-- 1D binomial basis function `x ↦ (x.val.choose k : ZMod p)`. -/
def binom1D (p : ℕ) (k : Fin p) : ZMod p → ZMod p :=
  fun x => (x.val.choose k.val : ZMod p)

/-- Span of 1D binomial basis functions of degree `≤ d`. -/
def binom1DSpan (p : ℕ) (d : ℕ) : Submodule (ZMod p) (ZMod p → ZMod p) :=
  Submodule.span (ZMod p) { f | ∃ k : Fin p, k.val ≤ d ∧ f = binom1D p k }

/-- Falling factorial cast to `ZMod p` equals `∏ j ∈ range d, (x - j)`. -/
lemma descFactorial_cast_eq_prod (x : ZMod p) (d : ℕ) :
    ((x.val.descFactorial d : ℕ) : ZMod p) = ∏ j ∈ Finset.range d, (x - (j : ZMod p)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hx : d ≤ x.val
    · rw [Nat.cast_sub hx, ZMod.natCast_zmod_val, mul_comm]
    · have hlt : x.val < d := by omega
      have hzero_l : (x.val - d : ℕ) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
      have hzero_r : (∏ j ∈ Finset.range d, (x - (j : ZMod p))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
        rw [ZMod.natCast_zmod_val, sub_self]
      simp [hzero_l, hzero_r]

/-- The product `∏ j ∈ range d, (x - j)` equals `x^d` plus a linear combination of lower powers. -/
lemma prod_sub_range_eq_pow_add (d : ℕ) :
    ∃ c : ℕ → ZMod p,
      ∀ x : ZMod p, (∏ j ∈ Finset.range d, (x - (j : ZMod p))) =
        x ^ d + ∑ k ∈ Finset.range d, c k * x ^ k := by
  induction d with
  | zero =>
    exact ⟨fun _ => 0, fun _ => by simp⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : ℕ → ZMod p := fun k =>
      if k = 0 then -(d : ZMod p) * c 0
      else if k = d then c (d - 1) - (d : ZMod p)
      else c (k - 1) - (d : ZMod p) * c k
    refine ⟨c', fun x => ?_⟩
    rw [Finset.prod_range_succ, hc x]
    rcases d with _ | d
    · simp [c']
    · have hsplit :
          (x ^ (d + 1) + ∑ k ∈ Finset.range (d + 1), c k * x ^ k) * (x - ((d + 1 : ℕ) : ZMod p)) =
            x ^ (d + 2) +
              (c d - ((d + 1 : ℕ) : ZMod p)) * x ^ (d + 1) +
              (∑ k ∈ Finset.Ico 1 (d + 1),
                (c (k - 1) - ((d + 1 : ℕ) : ZMod p) * c k) * x ^ k) +
              (-((d + 1 : ℕ) : ZMod p) * c 0) * x ^ 0 := by
        have h1 : (∑ k ∈ Finset.range (d + 1), c k * x ^ k) * x =
            c d * x ^ (d + 1) + ∑ k ∈ Finset.Ico 1 (d + 1), c (k - 1) * x ^ k := by
          rw [Finset.sum_mul, Finset.sum_range_succ]
          have hreindex : (∑ k ∈ Finset.range d, c k * x ^ k * x) =
              ∑ k ∈ Finset.Ico 1 (d + 1), c (k - 1) * x ^ k := by
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
            · intro k₁ _ k₂ _ h; omega
            · intro k hk
              obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
              exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; simp [pow_succ]; ring
          rw [hreindex, add_comm]
          congr 1; rw [pow_succ]; ring
        have h2 : (∑ k ∈ Finset.range (d + 1), c k * x ^ k) * ((d + 1 : ℕ) : ZMod p) =
            ((d + 1 : ℕ) : ZMod p) * c 0 * x ^ 0 +
              ∑ k ∈ Finset.Ico 1 (d + 1), (((d + 1 : ℕ) : ZMod p) * c k) * x ^ k := by
          rw [Finset.sum_mul, Finset.sum_range_succ']
          have hIco : (∑ k ∈ Finset.range d, c (k + 1) * x ^ (k + 1) * ((d + 1 : ℕ) : ZMod p)) =
              ∑ k ∈ Finset.Ico 1 (d + 1), (((d + 1 : ℕ) : ZMod p) * c k) * x ^ k := by
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
            · intro k₁ _ k₂ _ h; omega
            · intro k hk
              obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
              exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; ring
          rw [hIco, add_comm]; ring
        calc
          (x ^ (d + 1) + ∑ k ∈ Finset.range (d + 1), c k * x ^ k) * (x - ((d + 1 : ℕ) : ZMod p))
              = x ^ (d + 1) * x - x ^ (d + 1) * ((d + 1 : ℕ) : ZMod p) +
                  (∑ k ∈ Finset.range (d + 1), c k * x ^ k) * x -
                  (∑ k ∈ Finset.range (d + 1), c k * x ^ k) * ((d + 1 : ℕ) : ZMod p) := by ring
          _ = x ^ (d + 2) - x ^ (d + 1) * ((d + 1 : ℕ) : ZMod p) +
                (c d * x ^ (d + 1) + ∑ k ∈ Finset.Ico 1 (d + 1), c (k - 1) * x ^ k) -
                (((d + 1 : ℕ) : ZMod p) * c 0 * x ^ 0 +
                  ∑ k ∈ Finset.Ico 1 (d + 1), (((d + 1 : ℕ) : ZMod p) * c k) * x ^ k) := by
                rw [h1, h2, show x ^ (d + 1) * x = x ^ (d + 2) by ring]
          _ = x ^ (d + 2) + (c d - ((d + 1 : ℕ) : ZMod p)) * x ^ (d + 1) +
                (∑ k ∈ Finset.Ico 1 (d + 1),
                  (c (k - 1) * x ^ k - (((d + 1 : ℕ) : ZMod p) * c k) * x ^ k)) +
                (-((d + 1 : ℕ) : ZMod p) * c 0) * x ^ 0 := by
                rw [Finset.sum_sub_distrib]; ring
          _ = _ := by
                congr 2
                refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hsplit]
      -- Assemble `Finset.range (d + 2)` from `0`, `Ico 1 (d + 1)`, and `d + 1`.
      have hrange : (∑ k ∈ Finset.range (d + 2), c' k * x ^ k) =
          c' 0 * x ^ 0 + (∑ k ∈ Finset.Ico 1 (d + 1), c' k * x ^ k) + c' (d + 1) * x ^ (d + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hIco : (∑ k ∈ Finset.range d, c' (k + 1) * x ^ (k + 1)) =
            ∑ k ∈ Finset.Ico 1 (d + 1), c' k * x ^ k := by
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
          · intro k₁ _ k₂ _ h; omega
          · intro k hk
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _; rfl
        rw [hIco, add_comm (∑ k ∈ Finset.Ico 1 (d + 1), c' k * x ^ k)]
      rw [hrange]
      have h0 : c' 0 = -((d + 1 : ℕ) : ZMod p) * c 0 := by simp [c']
      have hd1 : c' (d + 1) = c d - ((d + 1 : ℕ) : ZMod p) := by simp [c']
      have hmid : (∑ k ∈ Finset.Ico 1 (d + 1), c' k * x ^ k) =
          ∑ k ∈ Finset.Ico 1 (d + 1),
            (c (k - 1) - ((d + 1 : ℕ) : ZMod p) * c k) * x ^ k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
        have hk0 : k ≠ 0 := by omega
        have hkd : k ≠ d + 1 := by omega
        simp [c', hk0, hkd]
      rw [h0, hd1, hmid]
      ring

omit hp in
/-- Monotonicity of `binom1DSpan`. -/
lemma binom1DSpan_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    binom1DSpan p d₁ ≤ binom1DSpan p d₂ := by
  apply Submodule.span_mono
  rintro f ⟨k, hk, rfl⟩
  exact ⟨k, le_trans hk h, rfl⟩

/-- Every monomial `x ↦ x ^ d` lies in `binom1DSpan p d` (for ANY `d : ℕ`!). -/
lemma pow_mem_binom1DSpan (d : ℕ) :
    (fun x : ZMod p => x ^ d) ∈ binom1DSpan p d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hdp : d < p
    · -- `d < p`: `(d !) * binom(x, d) = x^d + lower powers`!
      obtain ⟨c, hc⟩ := prod_sub_range_eq_pow_add (p := p) d
      have heq : (fun x : ZMod p => x ^ d) =
          ((d.factorial : ℕ) : ZMod p) • binom1D p ⟨d, hdp⟩ -
            ∑ k ∈ Finset.range d, (c k) • (fun x : ZMod p => x ^ k) := by
        funext x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, binom1D]
        have hdf : ((d.factorial : ℕ) : ZMod p) * (x.val.choose d : ZMod p) =
            ∏ j ∈ Finset.range d, (x - (j : ZMod p)) := by
          rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
            descFactorial_cast_eq_prod]
        rw [hdf, hc x]
        ring
      rw [heq]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, hdp⟩, le_rfl, rfl⟩)
      · refine Submodule.sum_mem _ (fun k hk => ?_)
        have hklt : k < d := Finset.mem_range.mp hk
        exact Submodule.smul_mem _ _ (binom1DSpan_mono (le_of_lt hklt) (ih k hklt))
    · -- `d ≥ p`: `x^d = x^(d - (p - 1))` for all `x : ZMod p` (including `x = 0`!).
      have hp2 : 2 ≤ p := hp.out.two_le
      have hred : (fun x : ZMod p => x ^ d) = (fun x : ZMod p => x ^ (d - (p - 1))) := by
        funext x
        have hsplit : d = (d - p) + p := by omega
        have hsplit2 : d - (p - 1) = (d - p) + 1 := by omega
        conv_rhs => rw [hsplit2]
        conv_lhs => rw [hsplit]
        rw [pow_add, ZMod.pow_card, pow_add, pow_one]
      rw [hred]
      exact binom1DSpan_mono (by omega) (ih (d - (p - 1)) (by omega))

/-- Every function `g : ZMod p → ZMod p` lies in `binom1DSpan p (p - 1)`. -/
lemma any_fun_mem_binom1DSpan (g : ZMod p → ZMod p) :
    g ∈ binom1DSpan p (p - 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hlag : g = ∑ a : ZMod p, (g a) • (fun x : ZMod p => 1 - (x - a) ^ (p - 1)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · rw [sub_self, zero_pow (by omega : p - 1 ≠ 0), sub_zero, mul_one]
    · intro a _ hax
      rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hax.symm), sub_self, mul_zero]
    · simp
  rw [hlag]
  refine Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ ?_)
  have h1 : (fun _ : ZMod p => (1 : ZMod p)) ∈ binom1DSpan p (p - 1) := by
    simpa [pow_zero] using binom1DSpan_mono (Nat.zero_le (p - 1)) (pow_mem_binom1DSpan (p := p) 0)
  have h2 : (fun x : ZMod p => (x - a) ^ (p - 1)) ∈ binom1DSpan p (p - 1) := by
    have hexp : (fun x : ZMod p => (x - a) ^ (p - 1)) =
        ∑ k ∈ Finset.range p,
          (((-a) ^ (p - 1 - k) * ((p - 1).choose k : ZMod p)) • (fun x : ZMod p => x ^ k)) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sub_eq_add_neg, add_pow, show p - 1 + 1 = p by omega]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hexp]
    refine Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ ?_)
    have hklt : k < p := Finset.mem_range.mp hk
    exact binom1DSpan_mono (by omega) (pow_mem_binom1DSpan (p := p) k)
  exact Submodule.sub_mem _ h1 h2

/-- Allowed 4-digit Mahler indices `(i₀, j₀, i₁, j₁) ∈ (Fin p)⁴`:
either `i₁ + j₁ ≤ p - 2` (equivalently `i₁ + j₁ + 2 ≤ p`),
or `i₁ + j₁ = p - 1` (equivalently `i₁ + j₁ + 1 = p`) and `i₀ + j₀ ≤ p`. -/
def IsAllowedIdx (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : Prop :=
  idx.2.2.1.val + idx.2.2.2.val + 2 ≤ p ∨
    (idx.2.2.1.val + idx.2.2.2.val + 1 = p ∧ idx.1.val + idx.2.1.val ≤ p)

instance (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) : Decidable (IsAllowedIdx p idx) := by
  unfold IsAllowedIdx
  infer_instance

/-- The 4-digit Mahler basis function on `(ZMod p)² × (ZMod p)²`. -/
def mahlerBasis (p : ℕ) (idx : Fin p × Fin p × Fin p × Fin p) :
    (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p :=
  fun rv =>
    (rv.1.1.val.choose idx.1.val : ZMod p) *
    (rv.1.2.val.choose idx.2.1.val : ZMod p) *
    (rv.2.1.val.choose idx.2.2.1.val : ZMod p) *
    (rv.2.2.val.choose idx.2.2.2.val : ZMod p)

/-- Submodule of functions `(r, v) ↦ ZMod p` spanned by allowed 4-digit Mahler basis functions. -/
def allowedMahlerSubmodule (p : ℕ) :
    Submodule (ZMod p) (((ZMod p × ZMod p) × (ZMod p × ZMod p)) → ZMod p) :=
  Submodule.span (ZMod p)
    { f | ∃ idx : Fin p × Fin p × Fin p × Fin p, IsAllowedIdx p idx ∧ f = mahlerBasis p idx }

/-- Tensor product helper: if `f₁ ∈ binom1DSpan p d₁`, `f₂ ∈ binom1DSpan p d₂`,
`g₁ ∈ binom1DSpan p e₁`, `g₂ ∈ binom1DSpan p e₂`, and every quadruple of bounds satisfies
`IsAllowedIdx`, then their 4-way tensor product lies in `allowedMahlerSubmodule p`. -/
lemma tensor4_mem_allowed {d₁ d₂ e₁ e₂ : ℕ}
    {f₁ f₂ g₁ g₂ : ZMod p → ZMod p}
    (hf₁ : f₁ ∈ binom1DSpan p d₁) (hf₂ : f₂ ∈ binom1DSpan p d₂)
    (hg₁ : g₁ ∈ binom1DSpan p e₁) (hg₂ : g₂ ∈ binom1DSpan p e₂)
    (hallow : ∀ i₀ j₀ i₁ j₁ : Fin p,
      i₀.val ≤ d₁ → j₀.val ≤ d₂ → i₁.val ≤ e₁ → j₁.val ≤ e₂ →
        IsAllowedIdx p (i₀, j₀, i₁, j₁)) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      f₁ rv.1.1 * f₂ rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) ∈ allowedMahlerSubmodule p := by
  -- Induction on each of the four `Submodule.span` memberships in turn!
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₁
  · rintro _ ⟨i₀, hi₀, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₂
    · rintro _ ⟨j₀, hj₀, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg₁
      · rintro _ ⟨i₁, hi₁, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg₂
        · rintro _ ⟨j₁, hj₁, rfl⟩
          exact Submodule.subset_span
            ⟨(i₀, j₀, i₁, j₁), hallow i₀ j₀ i₁ j₁ hi₀ hj₀ hi₁ hj₁, rfl⟩
        · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
        · intro x y _ _ hx hy
          have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
              binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * binom1D p i₁ rv.2.1 * (x + y) rv.2.2) =
              (fun rv => binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * binom1D p i₁ rv.2.1 * x rv.2.2) +
              (fun rv => binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * binom1D p i₁ rv.2.1 * y rv.2.2) := by
            funext rv; simp [mul_add]
          rw [this]; exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
              binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * binom1D p i₁ rv.2.1 * (a • x) rv.2.2) =
              a • (fun rv => binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * binom1D p i₁ rv.2.1 * x rv.2.2) := by
            funext rv; simp [smul_eq_mul]; ring
          rw [this]; exact Submodule.smul_mem _ a hx
      · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
      · intro x y _ _ hx hy
        have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
            binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * (x + y) rv.2.1 * g₂ rv.2.2) =
            (fun rv => binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * x rv.2.1 * g₂ rv.2.2) +
            (fun rv => binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * y rv.2.1 * g₂ rv.2.2) := by
          funext rv; simp; ring
        rw [this]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx
        have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
            binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * (a • x) rv.2.1 * g₂ rv.2.2) =
            a • (fun rv => binom1D p i₀ rv.1.1 * binom1D p j₀ rv.1.2 * x rv.2.1 * g₂ rv.2.2) := by
          funext rv; simp [smul_eq_mul]; ring
        rw [this]; exact Submodule.smul_mem _ a hx
    · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
    · intro x y _ _ hx hy
      have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          binom1D p i₀ rv.1.1 * (x + y) rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) =
          (fun rv => binom1D p i₀ rv.1.1 * x rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) +
          (fun rv => binom1D p i₀ rv.1.1 * y rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) := by
        funext rv; simp; ring
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          binom1D p i₀ rv.1.1 * (a • x) rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) =
          a • (fun rv => binom1D p i₀ rv.1.1 * x rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) := by
        funext rv; simp [smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem _ a hx
  · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
  · intro x y _ _ hx hy
    have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        (x + y) rv.1.1 * f₂ rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) =
        (fun rv => x rv.1.1 * f₂ rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) +
        (fun rv => y rv.1.1 * f₂ rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) := by
      funext rv; simp; ring
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        (a • x) rv.1.1 * f₂ rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) =
        a • (fun rv => x rv.1.1 * f₂ rv.1.2 * g₁ rv.2.1 * g₂ rv.2.2) := by
      funext rv; simp [smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ a hx

/-- Any function `g(r) * v₁^a * v₂^b` with `a + b ≤ p - 2` lies in `allowedMahlerSubmodule p`. -/
lemma any_r_mul_low_v_mem_allowed (g : ZMod p × ZMod p → ZMod p) {a b : ℕ}
    (hab : a + b + 2 ≤ p) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      g rv.1 * rv.2.1 ^ a * rv.2.2 ^ b) ∈ allowedMahlerSubmodule p := by
  -- Decompose `g r = ∑ r₀, g r₀ * δ_{r₀.1}(r.1) * δ_{r₀.2}(r.2)`.
  have hg : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      g rv.1 * rv.2.1 ^ a * rv.2.2 ^ b) =
      ∑ r₀ : ZMod p × ZMod p, (g r₀) •
        (fun rv => (if rv.1.1 = r₀.1 then (1 : ZMod p) else 0) *
          (if rv.1.2 = r₀.2 then (1 : ZMod p) else 0) *
          rv.2.1 ^ a * rv.2.2 ^ b) := by
    funext ⟨r, v⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp [mul_assoc]
    · intro r₀ _ hne
      rcases r with ⟨r1, r2⟩; rcases r₀ with ⟨a1, a2⟩
      by_cases h1 : r1 = a1
      · have h2 : r2 ≠ a2 := fun h2 => hne (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · simp
  rw [hg]
  refine Submodule.sum_mem _ (fun r₀ _ => Submodule.smul_mem _ _ ?_)
  exact tensor4_mem_allowed (p := p)
    (any_fun_mem_binom1DSpan (p := p) (fun x => if x = r₀.1 then (1 : ZMod p) else 0))
    (any_fun_mem_binom1DSpan (p := p) (fun x => if x = r₀.2 then (1 : ZMod p) else 0))
    (pow_mem_binom1DSpan (p := p) a) (pow_mem_binom1DSpan (p := p) b)
    (fun i₀ j₀ i₁ j₁ _ _ hi₁ hj₁ => Or.inl (by dsimp only; omega))

/-- For `p = 2`, ANY function `g(r) * v₁^a * v₂^b` with `a + b ≤ 1` lies in
`allowedMahlerSubmodule 2`. -/
lemma any_r_mul_v_le_one_mem_allowed_two (hp2 : p = 2) (g : ZMod p × ZMod p → ZMod p)
    {a b : ℕ} (hab : a + b ≤ 1) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      g rv.1 * rv.2.1 ^ a * rv.2.2 ^ b) ∈ allowedMahlerSubmodule p := by
  have hg : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      g rv.1 * rv.2.1 ^ a * rv.2.2 ^ b) =
      ∑ r₀ : ZMod p × ZMod p, (g r₀) •
        (fun rv => (if rv.1.1 = r₀.1 then (1 : ZMod p) else 0) *
          (if rv.1.2 = r₀.2 then (1 : ZMod p) else 0) *
          rv.2.1 ^ a * rv.2.2 ^ b) := by
    funext ⟨r, v⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp [mul_assoc]
    · intro r₀ _ hne
      rcases r with ⟨r1, r2⟩; rcases r₀ with ⟨a1, a2⟩
      by_cases h1 : r1 = a1
      · have h2 : r2 ≠ a2 := fun h2 => hne (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · simp
  rw [hg]
  refine Submodule.sum_mem _ (fun r₀ _ => Submodule.smul_mem _ _ ?_)
  exact tensor4_mem_allowed (p := p)
    (any_fun_mem_binom1DSpan (p := p) (fun x => if x = r₀.1 then (1 : ZMod p) else 0))
    (any_fun_mem_binom1DSpan (p := p) (fun x => if x = r₀.2 then (1 : ZMod p) else 0))
    (pow_mem_binom1DSpan (p := p) a) (pow_mem_binom1DSpan (p := p) b)
    (fun i₀ j₀ i₁ j₁ _ _ hi₁ hj₁ => by
      have hi₀lt := i₀.isLt; have hj₀lt := j₀.isLt
      by_cases h0 : i₁.val + j₁.val = 0
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)

/-- Monomial `r₁^c * r₂^d * v₁^a * v₂^b` with `c + d ≤ p` and `a + b ≤ p - 1` lies in
`allowedMahlerSubmodule p`. -/
lemma monom_r_v_mem_allowed {c d a b : ℕ} (hcd : c + d ≤ p) (hab : a + b + 1 ≤ p) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      rv.1.1 ^ c * rv.1.2 ^ d * rv.2.1 ^ a * rv.2.2 ^ b) ∈ allowedMahlerSubmodule p := by
  exact tensor4_mem_allowed (p := p)
    (pow_mem_binom1DSpan (p := p) c) (pow_mem_binom1DSpan (p := p) d)
    (pow_mem_binom1DSpan (p := p) a) (pow_mem_binom1DSpan (p := p) b)
    (fun i₀ j₀ i₁ j₁ hi₀ hj₀ hi₁ hj₁ => by
      by_cases hle : i₁.val + j₁.val + 2 ≤ p
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)

/-- Submodule of functions `r ↦ ZMod p` spanned by monomials `r₁^c * r₂^d` of degree `c + d ≤ D`. -/
def rPolySpan (p : ℕ) (D : ℕ) : Submodule (ZMod p) (ZMod p × ZMod p → ZMod p) :=
  Submodule.span (ZMod p)
    { g | ∃ c d : ℕ, c + d ≤ D ∧ g = fun r => r.1 ^ c * r.2 ^ d }

omit hp in
/-- Monotonicity of `rPolySpan`. -/
lemma rPolySpan_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : rPolySpan p D₁ ≤ rPolySpan p D₂ := by
  apply Submodule.span_mono
  rintro g ⟨c, d, hcd, rfl⟩
  exact ⟨c, d, le_trans hcd h, rfl⟩

/-- Product of `rPolySpan p D₁` and `rPolySpan p D₂` lies in `rPolySpan p (D₁ + D₂)`. -/
lemma rPolySpan_mul {D₁ D₂ : ℕ} {g₁ g₂ : ZMod p × ZMod p → ZMod p}
    (h₁ : g₁ ∈ rPolySpan p D₁) (h₂ : g₂ ∈ rPolySpan p D₂) :
    (fun r => g₁ r * g₂ r) ∈ rPolySpan p (D₁ + D₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨c₁, d₁, hc₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨c₂, d₂, hc₂, rfl⟩
      refine Submodule.subset_span ⟨c₁ + c₂, d₁ + d₂, by omega, ?_⟩
      funext r; rw [pow_add, pow_add]; ring
    · convert (rPolySpan p (D₁ + D₂)).zero_mem using 1; funext r; simp
    · intro x y _ _ hx hy
      have : (fun r : ZMod p × ZMod p => r.1 ^ c₁ * r.2 ^ d₁ * (x + y) r) =
          (fun r => r.1 ^ c₁ * r.2 ^ d₁ * x r) + (fun r => r.1 ^ c₁ * r.2 ^ d₁ * y r) := by
        funext r; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have : (fun r : ZMod p × ZMod p => r.1 ^ c₁ * r.2 ^ d₁ * (a • x) r) =
          a • (fun r => r.1 ^ c₁ * r.2 ^ d₁ * x r) := by
        funext r; simp [smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem _ a hx
  · convert (rPolySpan p (D₁ + D₂)).zero_mem using 1; funext r; simp
  · intro x y _ _ hx hy
    have : (fun r : ZMod p × ZMod p => (x + y) r * g₂ r) =
        (fun r => x r * g₂ r) + (fun r => y r * g₂ r) := by
      funext r; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    have : (fun r : ZMod p × ZMod p => (a • x) r * g₂ r) =
        a • (fun r => x r * g₂ r) := by
      funext r; simp [smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ a hx

/-- Constants lie in `rPolySpan p D`. -/
lemma const_mem_rPolySpan (c : ZMod p) (D : ℕ) :
    (fun _ : ZMod p × ZMod p => c) ∈ rPolySpan p D := by
  have : (fun _ : ZMod p × ZMod p => c) = c • (fun r : ZMod p × ZMod p => r.1 ^ 0 * r.2 ^ 0) := by
    funext r; simp
  rw [this]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, 0, Nat.zero_le D, rfl⟩)

/-- Affine linear forms `a * r₁ + b * r₂ + c` lie in `rPolySpan p 1`. -/
lemma affine_mem_rPolySpan (a b c : ZMod p) :
    (fun r : ZMod p × ZMod p => a * r.1 + b * r.2 + c) ∈ rPolySpan p 1 := by
  have h1 : (fun r : ZMod p × ZMod p => r.1) ∈ rPolySpan p 1 :=
    Submodule.subset_span ⟨1, 0, le_rfl, by funext r; simp⟩
  have h2 : (fun r : ZMod p × ZMod p => r.2) ∈ rPolySpan p 1 :=
    Submodule.subset_span ⟨0, 1, le_rfl, by funext r; simp⟩
  have h3 := const_mem_rPolySpan c 1
  have heq : (fun r : ZMod p × ZMod p => a * r.1 + b * r.2 + c) =
      a • (fun r => r.1) + b • (fun r => r.2) + (fun _ => c) := by
    funext r; simp [smul_eq_mul]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a h1)
    (Submodule.smul_mem _ b h2)) h3

/-- Powers of an `rPolySpan p 1` function lie in `rPolySpan p n`. -/
lemma pow_mem_rPolySpan {g : ZMod p × ZMod p → ZMod p} (hg : g ∈ rPolySpan p 1) (n : ℕ) :
    (fun r => g r ^ n) ∈ rPolySpan p n := by
  induction n with
  | zero => simpa [pow_zero] using const_mem_rPolySpan (p := p) 1 0
  | succ n ih =>
    have heq : (fun r => g r ^ (n + 1)) = (fun r => g r ^ n * g r) := by
      funext r; rw [pow_succ]
    rw [heq]
    exact rPolySpan_mul ih hg

/-- `slopeEval i` lies in `rPolySpan p 1`. -/
lemma slopeEval_mem_rPolySpan (i : Option (ZMod p)) :
    slopeEval i ∈ rPolySpan p 1 := by
  cases i with
  | none =>
    have h : slopeEval none = fun r : ZMod p × ZMod p => 1 * r.1 + 0 * r.2 + 0 := by
      funext r; simp [slopeEval]
    rw [h]; exact affine_mem_rPolySpan 1 0 0
  | some t =>
    have h : slopeEval (some t) = fun r : ZMod p × ZMod p => t * r.1 + 1 * r.2 + 0 := by
      funext r; simp [slopeEval]
    rw [h]; exact affine_mem_rPolySpan t 1 0

/-- Submodule of functions `(r, v) ↦ ZMod p` of `v`-degree `≤ D` (with arbitrary `r`-coefficients). -/
def vDegSpan (p : ℕ) (D : ℕ) :
    Submodule (ZMod p) (((ZMod p × ZMod p) × (ZMod p × ZMod p)) → ZMod p) :=
  Submodule.span (ZMod p)
    { F | ∃ (g : ZMod p × ZMod p → ZMod p) (a b : ℕ),
        a + b ≤ D ∧ F = fun rv => g rv.1 * rv.2.1 ^ a * rv.2.2 ^ b }

/-- `vDegSpan p (p - 2) ≤ allowedMahlerSubmodule p`. -/
lemma vDegSpan_le_allowed {D : ℕ} (hD : D + 2 ≤ p) :
    vDegSpan p D ≤ allowedMahlerSubmodule p := by
  rw [vDegSpan, Submodule.span_le]
  rintro F ⟨g, a, b, hab, rfl⟩
  exact any_r_mul_low_v_mem_allowed g (by omega)

/-- Multiplying an element of `vDegSpan p D` by an arbitrary `r`-function stays in `vDegSpan p D`. -/
lemma mul_r_mem_vDegSpan {D : ℕ} (h : ZMod p × ZMod p → ZMod p)
    {F : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p} (hF : F ∈ vDegSpan p D) :
    (fun rv => h rv.1 * F rv) ∈ vDegSpan p D := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨g, a, b, hab, rfl⟩
    refine Submodule.subset_span ⟨fun r => h r * g r, a, b, hab, ?_⟩
    funext rv; ring
  · convert (vDegSpan p D).zero_mem using 1; funext rv; simp
  · intro x y _ _ hx hy
    have : (fun rv => h rv.1 * (x + y) rv) = (fun rv => h rv.1 * x rv) + (fun rv => h rv.1 * y rv) := by
      funext rv; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have : (fun rv => h rv.1 * (c • x) rv) = c • (fun rv => h rv.1 * x rv) := by
      funext rv; simp [smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ c hx

/-- Multiplying `vDegSpan p D₁` by `vDegSpan p D₂` lies in `vDegSpan p (D₁ + D₂)`. -/
lemma vDegSpan_mul {D₁ D₂ : ℕ}
    {F₁ F₂ : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p}
    (h₁ : F₁ ∈ vDegSpan p D₁) (h₂ : F₂ ∈ vDegSpan p D₂) :
    (fun rv => F₁ rv * F₂ rv) ∈ vDegSpan p (D₁ + D₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨g₁, a₁, b₁, ha₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨g₂, a₂, b₂, ha₂, rfl⟩
      refine Submodule.subset_span ⟨fun r => g₁ r * g₂ r, a₁ + a₂, b₁ + b₂, by omega, ?_⟩
      funext rv; rw [pow_add, pow_add]; ring
    · convert (vDegSpan p (D₁ + D₂)).zero_mem using 1; funext rv; simp
    · intro x y _ _ hx hy
      have : (fun rv => g₁ rv.1 * rv.2.1 ^ a₁ * rv.2.2 ^ b₁ * (x + y) rv) =
          (fun rv => g₁ rv.1 * rv.2.1 ^ a₁ * rv.2.2 ^ b₁ * x rv) +
          (fun rv => g₁ rv.1 * rv.2.1 ^ a₁ * rv.2.2 ^ b₁ * y rv) := by
        funext rv; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have : (fun rv => g₁ rv.1 * rv.2.1 ^ a₁ * rv.2.2 ^ b₁ * (c • x) rv) =
          c • (fun rv => g₁ rv.1 * rv.2.1 ^ a₁ * rv.2.2 ^ b₁ * x rv) := by
        funext rv; simp [smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem _ c hx
  · convert (vDegSpan p (D₁ + D₂)).zero_mem using 1; funext rv; simp
  · intro x y _ _ hx hy
    have : (fun rv => (x + y) rv * F₂ rv) = (fun rv => x rv * F₂ rv) + (fun rv => y rv * F₂ rv) := by
      funext rv; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have : (fun rv => (c • x) rv * F₂ rv) = c • (fun rv => x rv * F₂ rv) := by
      funext rv; simp [smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ c hx

omit hp in
/-- Monotonicity of `vDegSpan`. -/
lemma vDegSpan_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : vDegSpan p D₁ ≤ vDegSpan p D₂ := by
  apply Submodule.span_mono
  rintro F ⟨g, a, b, hab, rfl⟩
  exact ⟨g, a, b, le_trans hab h, rfl⟩

/-- An arbitrary `r`-function lies in `vDegSpan p 0`. -/
lemma r_fun_mem_vDegSpan_zero (g : ZMod p × ZMod p → ZMod p) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => g rv.1) ∈ vDegSpan p 0 := by
  refine Submodule.subset_span ⟨g, 0, 0, le_rfl, ?_⟩
  funext rv; simp

/-- A linear form in `v` plus an arbitrary `r`-function lies in `vDegSpan p 1`. -/
lemma affine_v_mem_vDegSpan_one (α β : ZMod p) (h : ZMod p × ZMod p → ZMod p) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => α * rv.2.1 + β * rv.2.2 + h rv.1) ∈
      vDegSpan p 1 := by
  have h1 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => α * rv.2.1) ∈ vDegSpan p 1 :=
    Submodule.subset_span ⟨fun _ => α, 1, 0, le_rfl, by funext rv; simp⟩
  have h2 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => β * rv.2.2) ∈ vDegSpan p 1 :=
    Submodule.subset_span ⟨fun _ => β, 0, 1, le_rfl, by funext rv; simp⟩
  have h3 := vDegSpan_mono (Nat.zero_le 1) (r_fun_mem_vDegSpan_zero h)
  have heq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      α * rv.2.1 + β * rv.2.2 + h rv.1) =
      (fun rv => α * rv.2.1) + (fun rv => β * rv.2.2) + (fun rv => h rv.1) := by
    funext rv; rfl
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3

/-- `-slopeEval k (v - w r)` lies in `vDegSpan p 1`. -/
lemma neg_slopeEval_shift_mem_vDegSpan_one (k : Option (ZMod p))
    (w : ZMod p × ZMod p → ZMod p × ZMod p) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      -slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2)) ∈ vDegSpan p 1 := by
  cases k with
  | none =>
    have heq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        -slopeEval none (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2)) =
        (fun rv => (-1) * rv.2.1 + 0 * rv.2.2 + (w rv.1).1) := by
      funext rv; simp [slopeEval]; ring
    rw [heq]
    exact affine_v_mem_vDegSpan_one (-1) 0 (fun r => (w r).1)
  | some t =>
    have heq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        -slopeEval (some t) (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2)) =
        (fun rv => (-t) * rv.2.1 + (-1) * rv.2.2 + (t * (w rv.1).1 + (w rv.1).2)) := by
      funext rv; simp [slopeEval]; ring
    rw [heq]
    exact affine_v_mem_vDegSpan_one (-t) (-1) (fun r => t * (w r).1 + (w r).2)

/-- Product of `s : Finset ι` functions in `vDegSpan p 1` lies in `vDegSpan p s.card`. -/
lemma prod_vDegSpan_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p)
    (hF : ∀ i ∈ s, F i ∈ vDegSpan p 1) :
    (fun rv => ∏ i ∈ s, F i rv) ∈ vDegSpan p s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using r_fun_mem_vDegSpan_zero (p := p) (fun _ => 1)
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have heq : (fun rv => ∏ i ∈ insert a s, F i rv) =
        (fun rv => (∏ i ∈ s, F i rv) * F a rv) := by
      funext rv; rw [Finset.prod_insert ha, mul_comm]
    rw [heq]
    exact vDegSpan_mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
      (hF a (Finset.mem_insert_self a s))

/-- Pure `v`-polynomials of degree `≤ D` (constant in `r`). -/
def vPureSpan (p : ℕ) (D : ℕ) : Submodule (ZMod p) (ZMod p × ZMod p → ZMod p) :=
  Submodule.span (ZMod p)
    { q | ∃ a b : ℕ, a + b ≤ D ∧ q = fun v => v.1 ^ a * v.2 ^ b }

/-- Product of `vPureSpan p D₁` and `vPureSpan p D₂` lies in `vPureSpan p (D₁ + D₂)`. -/
lemma vPureSpan_mul {D₁ D₂ : ℕ} {q₁ q₂ : ZMod p × ZMod p → ZMod p}
    (h₁ : q₁ ∈ vPureSpan p D₁) (h₂ : q₂ ∈ vPureSpan p D₂) :
    (fun v => q₁ v * q₂ v) ∈ vPureSpan p (D₁ + D₂) := by
  exact rPolySpan_mul (p := p) h₁ h₂

/-- Product of `rPolySpan p Dr` with `vPureSpan p Dv` (for `Dr ≤ p` and `Dv ≤ p - 1`)
lies in `allowedMahlerSubmodule p`. -/
lemma rPoly_mul_vPure_mem_allowed {Dr Dv : ℕ} (hDr : Dr ≤ p) (hDv : Dv + 1 ≤ p)
    {g : ZMod p × ZMod p → ZMod p} {q : ZMod p × ZMod p → ZMod p}
    (hg : g ∈ rPolySpan p Dr) (hq : q ∈ vPureSpan p Dv) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => g rv.1 * q rv.2) ∈
      allowedMahlerSubmodule p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨c, d, hcd, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨a, b, hab, rfl⟩
      have heq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          (rv.1.1 ^ c * rv.1.2 ^ d) * (rv.2.1 ^ a * rv.2.2 ^ b)) =
          (fun rv => rv.1.1 ^ c * rv.1.2 ^ d * rv.2.1 ^ a * rv.2.2 ^ b) := by
        funext rv; ring
      rw [heq]
      exact monom_r_v_mem_allowed (by omega) (by omega)
    · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
    · intro x y _ _ hx hy
      have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          rv.1.1 ^ c * rv.1.2 ^ d * (x + y) rv.2) =
          (fun rv => rv.1.1 ^ c * rv.1.2 ^ d * x rv.2) +
          (fun rv => rv.1.1 ^ c * rv.1.2 ^ d * y rv.2) := by
        funext rv; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro α x _ hx
      have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          rv.1.1 ^ c * rv.1.2 ^ d * (α • x) rv.2) =
          α • (fun rv => rv.1.1 ^ c * rv.1.2 ^ d * x rv.2) := by
        funext rv; simp [smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem _ α hx
  · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
  · intro x y _ _ hx hy
    have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => (x + y) rv.1 * q rv.2) =
        (fun rv => x rv.1 * q rv.2) + (fun rv => y rv.1 * q rv.2) := by
      funext rv; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro α x _ hx
    have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => (α • x) rv.1 * q rv.2) =
        α • (fun rv => x rv.1 * q rv.2) := by
      funext rv; simp [smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ α hx

/-- For `p = 2`, ANY `r`-function times `vPureSpan 2 1` lies in `allowedMahlerSubmodule 2`. -/
lemma any_r_mul_vPure_one_mem_allowed_two (hp2 : p = 2)
    (g : ZMod p × ZMod p → ZMod p) {q : ZMod p × ZMod p → ZMod p}
    (hq : q ∈ vPureSpan p 1) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => g rv.1 * q rv.2) ∈
      allowedMahlerSubmodule p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨a, b, hab, rfl⟩
    have heq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        g rv.1 * (rv.2.1 ^ a * rv.2.2 ^ b)) =
        (fun rv => g rv.1 * rv.2.1 ^ a * rv.2.2 ^ b) := by
      funext rv; ring
    rw [heq]
    exact any_r_mul_v_le_one_mem_allowed_two hp2 g hab
  · convert (allowedMahlerSubmodule p).zero_mem using 1; funext rv; simp
  · intro x y _ _ hx hy
    have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => g rv.1 * (x + y) rv.2) =
        (fun rv => g rv.1 * x rv.2) + (fun rv => g rv.1 * y rv.2) := by
      funext rv; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro α x _ hx
    have : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => g rv.1 * (α • x) rv.2) =
        α • (fun rv => g rv.1 * x rv.2) := by
      funext rv; simp [smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ α hx

/-- Difference between a shifted linear product `∏_{m ∈ s} (L_m v + h_m r)` and its pure-`v`
leading part `∏_{m ∈ s} L_m v` has `v`-degree `≤ s.card - 1`. -/
lemma prod_shift_sub_pure_mem_vDegSpan {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (L : ι → ZMod p × ZMod p → ZMod p) (h : ι → ZMod p × ZMod p → ZMod p)
    (hL : ∀ i ∈ s, L i ∈ vPureSpan p 1) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      (∏ i ∈ s, (L i rv.2 + h i rv.1)) - (∏ i ∈ s, L i rv.2)) ∈
      vDegSpan p (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.zero_sub]
    convert (vDegSpan p 0).zero_mem using 1; funext rv; simp
  | @insert a s ha ih =>
    have hL_to_vDeg : ∀ q : ZMod p × ZMod p → ZMod p, ∀ D,
        q ∈ vPureSpan p D → (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => q rv.2) ∈ vDegSpan p D := by
      intro q D hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨u, v, huv, rfl⟩
        exact Submodule.subset_span ⟨fun _ => 1, u, v, huv, by funext rv; simp⟩
      · exact (vDegSpan p D).zero_mem
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro α x _ hx; exact Submodule.smul_mem _ α hx
    -- Algebraically: `(La + ha) * Ps - La * Qs = La * (Ps - Qs) + ha * Ps`.
    have heq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        (∏ i ∈ insert a s, (L i rv.2 + h i rv.1)) - (∏ i ∈ insert a s, L i rv.2)) =
        (fun rv => L a rv.2 * ((∏ i ∈ s, (L i rv.2 + h i rv.1)) - (∏ i ∈ s, L i rv.2))) +
        (fun rv => h a rv.1 * (∏ i ∈ s, (L i rv.2 + h i rv.1))) := by
      funext rv
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Pi.add_apply]
      ring
    rw [heq, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
    have hLa_vDeg : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => L a rv.2) ∈ vDegSpan p 1 :=
      hL_to_vDeg (L a) 1 (hL a (Finset.mem_insert_self a s))
    have hPs_vDeg : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        ∏ i ∈ s, (L i rv.2 + h i rv.1)) ∈ vDegSpan p s.card := by
      apply prod_vDegSpan_one s (fun i rv => L i rv.2 + h i rv.1)
      intro i hi
      exact Submodule.add_mem _ (hL_to_vDeg (L i) 1 (hL i (Finset.mem_insert_of_mem hi)))
        (vDegSpan_mono (Nat.zero_le 1) (r_fun_mem_vDegSpan_zero (h i)))
    have hterm2 := mul_r_mem_vDegSpan (h a) hPs_vDeg
    by_cases hs : s.card = 0
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs_emp
      convert hterm2 using 1; funext rv; simp
    · have hih := ih (fun i hi => hL i (Finset.mem_insert_of_mem hi))
      have hterm1 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          L a rv.2 * ((∏ i ∈ s, (L i rv.2 + h i rv.1)) - (∏ i ∈ s, L i rv.2))) ∈
          vDegSpan p s.card := by
        have h1 := vDegSpan_mul hLa_vDeg hih
        rwa [show 1 + (s.card - 1) = s.card by omega] at h1
      exact Submodule.add_mem _ hterm1 hterm2

/-- **Main Theorem of `MixedCarry.lean`**:
For every prime `p ≥ 2`, every shift `w : (ZMod p)² → (ZMod p)²`, and every family of low-degree
corrections `ψ : Option (ZMod p) → Option (ZMod p) → (ZMod p)² → ZMod p` satisfying
`3 ≤ p → ∀ i k, ψ i k ∈ rPolySpan p (p - 1)`, the local defect function
`(r, v) ↦ ∑ i, ℓ i r * ∏_{k ≠ i} (-ℓ k (v - w r) + mixedCarry k r + ψ i k r)`
lies in `allowedMahlerSubmodule p`. -/
theorem local_defect_mem_allowedMahlerSubmodule
    (w : ZMod p × ZMod p → ZMod p × ZMod p)
    (ψ : Option (ZMod p) → Option (ZMod p) → (ZMod p × ZMod p) → ZMod p)
    (hψ : 3 ≤ p → ∀ i k, ψ i k ∈ rPolySpan p (p - 1)) :
    (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      ∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          (-slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2) +
            mixedCarry k rv.1 + ψ i k rv.1)) ∈
      allowedMahlerSubmodule p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  -- Abbreviations for the `v`-shifted linear part `A k` and `r`-only part `B i k`.
  let A : Option (ZMod p) → (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p :=
    fun k rv => -slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2)
  let B : Option (ZMod p) → Option (ZMod p) → ZMod p × ZMod p → ZMod p :=
    fun i k r => mixedCarry k r + ψ i k r
  -- Expand each product `∏_{k ≠ i} (A k + B i k)` over subsets `S ⊆ univ.erase i` using `prod_add`.
  have hexpand : ∀ rv : (ZMod p × ZMod p) × (ZMod p × ZMod p),
      (∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, (A k rv + B i k rv.1)) =
      -- `S = ∅` part:
      (∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, A k rv) +
      -- `|S| = 1`, `mixedCarry` part:
      (∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
        slopeEval i rv.1 * mixedCarry k rv.1 *
          ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) +
      -- `|S| = 1`, `ψ` part:
      (∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
        slopeEval i rv.1 * ψ i k rv.1 *
          ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) +
      -- `|S| ≥ 2` part:
      (∑ i : Option (ZMod p),
        ∑ S ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).powerset.filter (fun S => 2 ≤ S.card),
          slopeEval i rv.1 * (∏ k ∈ S, B i k rv.1) *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i) \ S, A m rv) := by
    intro rv
    have hsingle : ∀ i : Option (ZMod p),
        slopeEval i rv.1 *
          ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, (A k rv + B i k rv.1) =
        (slopeEval i rv.1 * ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, A k rv) +
        (∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          slopeEval i rv.1 * mixedCarry k rv.1 *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) +
        (∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          slopeEval i rv.1 * ψ i k rv.1 *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) +
        (∑ S ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).powerset.filter (fun S => 2 ≤ S.card),
          slopeEval i rv.1 * (∏ k ∈ S, B i k rv.1) *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i) \ S, A m rv) := by
      intro i
      let U := (Finset.univ : Finset (Option (ZMod p))).erase i
      have hpa := Finset.prod_add (fun k => B i k rv.1) (fun k => A k rv) U
      have hcomm : (∏ k ∈ U, (A k rv + B i k rv.1)) = ∏ k ∈ U, (B i k rv.1 + A k rv) :=
        Finset.prod_congr rfl (fun k _ => add_comm _ _)
      rw [hcomm, hpa, Finset.mul_sum]
      -- Partition `U.powerset` into `card = 0`, `card = 1`, and `2 ≤ card`.
      let P0 := U.powerset.filter (fun S => S.card = 0)
      let P1 := U.powerset.filter (fun S => S.card = 1)
      let P2 := U.powerset.filter (fun S => 2 ≤ S.card)
      have hpart : ∀ f : Finset (Option (ZMod p)) → ZMod p,
          (∑ S ∈ U.powerset, f S) =
            (∑ S ∈ P0, f S) + (∑ S ∈ P1, f S) + (∑ S ∈ P2, f S) := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun S => 2 ≤ S.card)]
        have hlt2 : U.powerset.filter (fun S => ¬ 2 ≤ S.card) = P0 ∪ P1 := by
          ext S; simp only [P0, P1, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hS, hlt⟩; by_cases h0 : S.card = 0
            · exact Or.inl ⟨hS, h0⟩
            · exact Or.inr ⟨hS, by omega⟩
          · rintro (⟨hS, h0⟩ | ⟨hS, h1⟩) <;> exact ⟨hS, by omega⟩
        have hdisj : Disjoint P0 P1 := by
          rw [Finset.disjoint_left]
          intro S h0 h1
          have c0 := (Finset.mem_filter.mp h0).2
          have c1 := (Finset.mem_filter.mp h1).2
          omega
        rw [hlt2, Finset.sum_union hdisj, add_comm]
      rw [hpart]
      -- Evaluate `P0` (`S = ∅`).
      have hP0 : P0 = {∅} := by
        ext S
        simp only [P0, Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl; exact ⟨Finset.empty_subset U, rfl⟩
      have hsum0 : (∑ S ∈ P0, slopeEval i rv.1 * ((∏ k ∈ S, B i k rv.1) * ∏ m ∈ U \ S, A m rv)) =
          slopeEval i rv.1 * ∏ k ∈ U, A k rv := by
        rw [hP0, Finset.sum_singleton, Finset.prod_empty, one_mul, Finset.sdiff_empty]
      -- Evaluate `P1` (`S = {k}` for `k ∈ U`).
      have hsum1 : (∑ S ∈ P1, slopeEval i rv.1 * ((∏ k ∈ S, B i k rv.1) * ∏ m ∈ U \ S, A m rv)) =
          (∑ k ∈ U, slopeEval i rv.1 * mixedCarry k rv.1 * ∏ m ∈ U.erase k, A m rv) +
          (∑ k ∈ U, slopeEval i rv.1 * ψ i k rv.1 * ∏ m ∈ U.erase k, A m rv) := by
        rw [← Finset.sum_add_distrib]
        symm
        refine Finset.sum_bij (fun k _ => ({k} : Finset (Option (ZMod p)))) ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hk),
            Finset.card_singleton k⟩
        · intro k₁ _ k₂ _ h; exact Finset.singleton_injective h
        · intro S hS
          obtain ⟨hSU, hcard⟩ := Finset.mem_filter.mp hS
          obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
          exact ⟨k, Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hSU), rfl⟩
        · intro k _
          rw [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
          simp only [B]; ring
      -- Match `P2` termwise.
      have hsum2 : (∑ S ∈ P2, slopeEval i rv.1 * ((∏ k ∈ S, B i k rv.1) * ∏ m ∈ U \ S, A m rv)) =
          ∑ S ∈ P2, slopeEval i rv.1 * (∏ k ∈ S, B i k rv.1) * ∏ m ∈ U \ S, A m rv :=
        Finset.sum_congr rfl (fun S _ => by ring)
      rw [hsum0, hsum1, hsum2]; ring
    simp_rw [hsingle, Finset.sum_add_distrib]
  have hfun_eq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      ∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, (A k rv + B i k rv.1)) =
      (fun rv => ∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, A k rv) +
      (fun rv => ∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
        slopeEval i rv.1 * mixedCarry k rv.1 *
          ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) +
      (fun rv => ∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
        slopeEval i rv.1 * ψ i k rv.1 *
          ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) +
      (fun rv => ∑ i : Option (ZMod p),
        ∑ S ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).powerset.filter (fun S => 2 ≤ S.card),
          slopeEval i rv.1 * (∏ k ∈ S, B i k rv.1) *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i) \ S, A m rv) := by
    funext rv; exact hexpand rv
  have hassoc : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      ∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          (-slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2) +
            mixedCarry k rv.1 + ψ i k rv.1)) =
      (fun rv => ∑ i : Option (ZMod p), slopeEval i rv.1 *
        ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, (A k rv + B i k rv.1)) := by
    funext rv; simp only [A, B, add_assoc]
  rw [hassoc, hfun_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · -- Part 1 (`S = ∅`): collapses by Identity 1 to `(-1)^p * (r₁ (v₂ - w₂ r) - r₂ (v₁ - w₁ r))`!
    have hpart1 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        ∑ i : Option (ZMod p), slopeEval i rv.1 *
          ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, A k rv) =
        ((-1 : ZMod p) ^ p) • (
          (fun rv => rv.1.1 * rv.2.2) -
          (fun rv => rv.1.2 * rv.2.1) +
          (fun rv => (rv.1.2 * (w rv.1).1 - rv.1.1 * (w rv.1).2) * rv.2.1 ^ 0 * rv.2.2 ^ 0)) := by
      funext rv
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, pow_zero, mul_one]
      have hneg : ∀ i : Option (ZMod p),
          (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, A k rv) =
            (-1 : ZMod p) ^ p *
              ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
                slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2) := by
        intro i
        have hcard : ((Finset.univ : Finset (Option (ZMod p))).erase i).card = p := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_option, ZMod.card]
          omega
        calc
          (∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, A k rv)
              = ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
                  ((-1 : ZMod p) * slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2)) := by
                refine Finset.prod_congr rfl (fun k _ => by simp [A])
          _ = (-1 : ZMod p) ^ p *
                ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
                  slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      simp_rw [hneg]
      have hpull : (∑ i : Option (ZMod p), slopeEval i rv.1 *
          ((-1 : ZMod p) ^ p *
            ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
              slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2))) =
          (-1 : ZMod p) ^ p *
            ∑ i : Option (ZMod p), slopeEval i rv.1 *
              ∏ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
                slopeEval k (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hpull, sum_slope_prod_erase]
      ring
    rw [hpart1]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
    · simpa using monom_r_v_mem_allowed (p := p) (c := 1) (d := 0) (a := 0) (b := 1)
        (by omega) (by omega)
    · simpa using monom_r_v_mem_allowed (p := p) (c := 0) (d := 1) (a := 1) (b := 0)
        (by omega) (by omega)
    · exact any_r_mul_low_v_mem_allowed (p := p) (a := 0) (b := 0)
        (fun r => r.2 * (w r).1 - r.1 * (w r).2) (by omega)
  · -- Part 2 (`|S| = 1`, `mixedCarry`): collapses by Identities 2 & 4 to
    -- `(-1)^(p - 1) * r₁ * r₂ * ((v₁ - w₁ r)^(p - 1) - (v₂ - w₂ r)^(p - 1))`!
    have hpart2 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        ∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          slopeEval i rv.1 * mixedCarry k rv.1 *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) =
        ((-1 : ZMod p) ^ (p - 1)) • (fun rv =>
          rv.1.1 * rv.1.2 *
            ((rv.2.1 - (w rv.1).1) ^ (p - 1) - (rv.2.2 - (w rv.1).2) ^ (p - 1))) := by
      funext rv
      simp only [Pi.smul_apply, smul_eq_mul]
      let z : ZMod p × ZMod p := (rv.2.1 - (w rv.1).1, rv.2.2 - (w rv.1).2)
      -- Swap sums over `i` and `k` (`k ≠ i`).
      have hswap : (∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
            slopeEval i rv.1 * mixedCarry k rv.1 *
              ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) =
          ∑ k : Option (ZMod p), mixedCarry k rv.1 *
            ∑ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase k,
              slopeEval i rv.1 *
                ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase k).erase i, A m rv := by
        have h1 : ∀ f : Option (ZMod p) → Option (ZMod p) → ZMod p,
            (∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i, f i k) =
            ∑ k : Option (ZMod p), ∑ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase k, f i k := by
          intro f
          have her : ∀ (a : Option (ZMod p)) (g : Option (ZMod p) → ZMod p),
              (∑ b ∈ (Finset.univ : Finset (Option (ZMod p))).erase a, g b) =
                ∑ b : Option (ZMod p), if b = a then 0 else g b := by
            intro a g
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl (fun b hb => ?_)
            simp [Finset.ne_of_mem_erase hb]
          simp_rw [her]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
          by_cases h : k = i
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [h1]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.erase_right_comm]; ring
      rw [hswap]
      -- Drop `k = none` (since `mixedCarry none = 0`) and sum over `t : ZMod p`.
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Option (ZMod p)))]
      rw [show mixedCarry (none : Option (ZMod p)) rv.1 = 0 from rfl, zero_mul, zero_add]
      have hbi : (∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase none,
          mixedCarry k rv.1 *
            ∑ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase k,
              slopeEval i rv.1 *
                ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase k).erase i, A m rv) =
          ∑ t : ZMod p, mixedCarry (some t) rv.1 *
            ((-1 : ZMod p) ^ (p - 1) *
              ((rv.1.1 * z.2 - rv.1.2 * z.1) * (t * z.1 + z.2) ^ (p - 2))) := by
        refine Finset.sum_bij (fun k hk =>
          Option.get k (Option.isSome_iff_ne_none.mpr (Finset.ne_of_mem_erase hk))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ h
          rcases k₁ with _ | t₁
          · exact absurd rfl (Finset.ne_of_mem_erase hk₁)
          · rcases k₂ with _ | t₂
            · exact absurd rfl (Finset.ne_of_mem_erase hk₂)
            · exact congrArg some h
        · intro t _; exact ⟨some t, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, rfl⟩
        · intro k hk
          rcases k with _ | t
          · exact absurd rfl (Finset.ne_of_mem_erase hk)
          · simp only [Option.get_some]
            congr 1
            have hneg2 : ∀ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
                (∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i, A m rv) =
                  (-1 : ZMod p) ^ (p - 1) *
                    ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
                      slopeEval m z := by
              intro i hi
              have hcard : (((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i).card =
                  p - 1 := by
                rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_option, ZMod.card]
                omega
              calc
                (∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i, A m rv)
                    = ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
                        ((-1 : ZMod p) * slopeEval m z) :=
                      Finset.prod_congr rfl (fun m _ => by simp [A, z])
                _ = (-1 : ZMod p) ^ (p - 1) *
                      ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
                        slopeEval m z := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
            rw [Finset.sum_congr rfl (fun i hi => by rw [hneg2 i hi])]
            have hpull : (∑ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
                slopeEval i rv.1 *
                  ((-1 : ZMod p) ^ (p - 1) *
                    ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
                      slopeEval m z)) =
                (-1 : ZMod p) ^ (p - 1) *
                  ∑ i ∈ (Finset.univ : Finset (Option (ZMod p))).erase (some t),
                    slopeEval i rv.1 *
                      ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase (some t)).erase i,
                        slopeEval m z := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
            rw [hpull, sum_slope_prod_erase_erase]
      rw [hbi]
      have hpull : (∑ t : ZMod p, mixedCarry (some t) rv.1 *
          ((-1 : ZMod p) ^ (p - 1) *
            ((rv.1.1 * z.2 - rv.1.2 * z.1) * (t * z.1 + z.2) ^ (p - 2)))) =
          (-1 : ZMod p) ^ (p - 1) *
            ∑ t : ZMod p, mixedCarry (some t) rv.1 *
              (rv.1.1 * z.2 - rv.1.2 * z.1) * (t * z.1 + z.2) ^ (p - 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
      rw [hpull, sum_mixedCarry_quotient]
    rw [hpart2]
    refine Submodule.smul_mem _ _ ?_
    -- Expand `(v₁ - w₁)^(p - 1)` and `(v₂ - w₂)^(p - 1)` by `add_pow`:
    -- top term `v₁^(p - 1)` has `r`-factor `r₁ * r₂` (degree `2 ≤ p`); lower terms have `v`-deg `≤ p - 2`!
    have hbin1 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        rv.1.1 * rv.1.2 * (rv.2.1 - (w rv.1).1) ^ (p - 1)) ∈ allowedMahlerSubmodule p := by
      have hexp : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          rv.1.1 * rv.1.2 * (rv.2.1 - (w rv.1).1) ^ (p - 1)) =
          (fun rv => rv.1.1 ^ 1 * rv.1.2 ^ 1 * rv.2.1 ^ (p - 1) * rv.2.2 ^ 0) +
          ∑ j ∈ Finset.range (p - 1),
            (fun rv => (rv.1.1 * rv.1.2 * (-(w rv.1).1) ^ (p - 1 - j) * ((p - 1).choose j : ZMod p)) *
              rv.2.1 ^ j * rv.2.2 ^ 0) := by
        funext rv
        simp only [Pi.add_apply, Finset.sum_apply, pow_zero, pow_one, mul_one]
        rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ, mul_add, Finset.mul_sum]
        simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hexp]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ (fun j hj => ?_))
      · exact monom_r_v_mem_allowed (by omega) (by omega)
      · have hjlt : j < p - 1 := Finset.mem_range.mp hj
        exact any_r_mul_low_v_mem_allowed (p := p) (a := j) (b := 0)
          (fun r => r.1 * r.2 * (-(w r).1) ^ (p - 1 - j) * ((p - 1).choose j : ZMod p)) (by omega)
    have hbin2 : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        rv.1.1 * rv.1.2 * (rv.2.2 - (w rv.1).2) ^ (p - 1)) ∈ allowedMahlerSubmodule p := by
      have hexp : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          rv.1.1 * rv.1.2 * (rv.2.2 - (w rv.1).2) ^ (p - 1)) =
          (fun rv => rv.1.1 ^ 1 * rv.1.2 ^ 1 * rv.2.1 ^ 0 * rv.2.2 ^ (p - 1)) +
          ∑ j ∈ Finset.range (p - 1),
            (fun rv => (rv.1.1 * rv.1.2 * (-(w rv.1).2) ^ (p - 1 - j) * ((p - 1).choose j : ZMod p)) *
              rv.2.1 ^ 0 * rv.2.2 ^ j) := by
        funext rv
        simp only [Pi.add_apply, Finset.sum_apply, pow_zero, pow_one, mul_one]
        rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ, mul_add, Finset.mul_sum]
        simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hexp]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ (fun j hj => ?_))
      · exact monom_r_v_mem_allowed (by omega) (by omega)
      · have hjlt : j < p - 1 := Finset.mem_range.mp hj
        exact any_r_mul_low_v_mem_allowed (p := p) (a := 0) (b := j)
          (fun r => r.1 * r.2 * (-(w r).2) ^ (p - 1 - j) * ((p - 1).choose j : ZMod p)) (by omega)
    have hsub : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        rv.1.1 * rv.1.2 * ((rv.2.1 - (w rv.1).1) ^ (p - 1) - (rv.2.2 - (w rv.1).2) ^ (p - 1))) =
        (fun rv => rv.1.1 * rv.1.2 * (rv.2.1 - (w rv.1).1) ^ (p - 1)) -
        (fun rv => rv.1.1 * rv.1.2 * (rv.2.2 - (w rv.1).2) ^ (p - 1)) := by
      funext rv; simp [mul_sub]
    rw [hsub]
    exact Submodule.sub_mem _ hbin1 hbin2
  · -- Part 3 (`|S| = 1`, `ψ` part): EACH `(i, k)` term individually lies in `allowedMahlerSubmodule p`!
    have hsum_eq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        ∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          slopeEval i rv.1 * ψ i k rv.1 *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) =
        ∑ i : Option (ZMod p), ∑ k ∈ (Finset.univ : Finset (Option (ZMod p))).erase i,
          (fun rv => slopeEval i rv.1 * ψ i k rv.1 *
            ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k, A m rv) := by
      funext rv; simp
    rw [hsum_eq]
    refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun k hk => ?_))
    let s := ((Finset.univ : Finset (Option (ZMod p))).erase i).erase k
    have hscard : s.card = p - 1 := by
      simp only [s]
      rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_option, ZMod.card]
      omega
    -- Decompose `A m rv = (-slopeEval m rv.2) + slopeEval m (w rv.1)`.
    let L : Option (ZMod p) → ZMod p × ZMod p → ZMod p := fun m v => -slopeEval m v
    let hshift : Option (ZMod p) → ZMod p × ZMod p → ZMod p := fun m r => slopeEval m (w r)
    have hA_eq : ∀ m rv, A m rv = L m rv.2 + hshift m rv.1 := by
      intro m rv
      cases m with
      | none => simp [A, L, hshift, slopeEval]; ring
      | some t => simp [A, L, hshift, slopeEval]; ring
    have hL_pure_all : ∀ m : Option (ZMod p), L m ∈ vPureSpan p 1 := by
      intro m
      cases m with
      | none =>
        have : L none = (-1 : ZMod p) • (fun v : ZMod p × ZMod p => v.1 ^ 1 * v.2 ^ 0) := by
          funext v; simp [L, slopeEval]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, 0, le_rfl, rfl⟩)
      | some t =>
        have : L (some t) = (-t) • (fun v : ZMod p × ZMod p => v.1 ^ 1 * v.2 ^ 0) +
            (-1 : ZMod p) • (fun v : ZMod p × ZMod p => v.1 ^ 0 * v.2 ^ 1) := by
          funext v; simp [L, slopeEval]; ring
        rw [this]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, 0, le_rfl, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 1, le_rfl, rfl⟩))
    have hprodL_pure : (fun v => ∏ m ∈ s, L m v) ∈ vPureSpan p (p - 1) := by
      rw [← hscard]
      have hgen : ∀ t : Finset (Option (ZMod p)), (fun v => ∏ m ∈ t, L m v) ∈ vPureSpan p t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          exact Submodule.subset_span ⟨0, 0, le_rfl, by funext v; simp⟩
        | @insert a t ha iht =>
          rw [Finset.card_insert_of_notMem ha]
          have heq : (fun v => ∏ m ∈ insert a t, L m v) = (fun v => (∏ m ∈ t, L m v) * L a v) := by
            funext v; rw [Finset.prod_insert ha, mul_comm]
          rw [heq]
          exact vPureSpan_mul iht (hL_pure_all a)
      exact hgen s
    -- Split `∏ A = (∏ A - ∏ L) + ∏ L`.
    have hsplit : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        slopeEval i rv.1 * ψ i k rv.1 * ∏ m ∈ s, A m rv) =
        (fun rv => (slopeEval i rv.1 * ψ i k rv.1) *
          ((∏ m ∈ s, (L m rv.2 + hshift m rv.1)) - (∏ m ∈ s, L m rv.2))) +
        (fun rv => (slopeEval i rv.1 * ψ i k rv.1) * (∏ m ∈ s, L m rv.2)) := by
      funext rv
      simp only [Pi.add_apply, hA_eq]
      ring
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · -- Lower `v`-degree part: in `vDegSpan p (p - 2) ≤ allowedMahlerSubmodule p`!
      have hdiff := prod_shift_sub_pure_mem_vDegSpan s L hshift (fun m _ => hL_pure_all m)
      rw [hscard] at hdiff
      exact vDegSpan_le_allowed (D := p - 1 - 1) (by omega)
        (mul_r_mem_vDegSpan (fun r => slopeEval i r * ψ i k r) hdiff)
    · -- Pure `v`-degree `p - 1` part:
      by_cases h2 : p = 2
      · rw [show p - 1 = 1 by omega] at hprodL_pure
        exact any_r_mul_vPure_one_mem_allowed_two h2 (fun r => slopeEval i r * ψ i k r) hprodL_pure
      · have hp3 : 3 ≤ p := by omega
        have hr_mem : (fun r => slopeEval i r * ψ i k r) ∈ rPolySpan p p := by
          have h1 := rPolySpan_mul (slopeEval_mem_rPolySpan i) (hψ hp3 i k)
          rwa [show 1 + (p - 1) = p by omega] at h1
        exact rPoly_mul_vPure_mem_allowed le_rfl (by omega) hr_mem hprodL_pure
  · -- Part 4 (`|S| ≥ 2`): `|(univ.erase i) \ S| ≤ p - 2`, so every term is in `vDegSpan p (p - 2)`!
    have hsum_eq : (fun rv : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        ∑ i : Option (ZMod p),
          ∑ S ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).powerset.filter (fun S => 2 ≤ S.card),
            slopeEval i rv.1 * (∏ k ∈ S, B i k rv.1) *
              ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i) \ S, A m rv) =
        ∑ i : Option (ZMod p),
          ∑ S ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i).powerset.filter (fun S => 2 ≤ S.card),
            (fun rv => (slopeEval i rv.1 * ∏ k ∈ S, B i k rv.1) *
              ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i) \ S, A m rv) := by
      funext rv; simp
    rw [hsum_eq]
    refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun S hS => ?_))
    obtain ⟨hSsub, hScard⟩ := Finset.mem_filter.mp hS
    have hsub : S ⊆ (Finset.univ : Finset (Option (ZMod p))).erase i :=
      Finset.mem_powerset.mp hSsub
    have hcard_U : ((Finset.univ : Finset (Option (ZMod p))).erase i).card = p := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_option, ZMod.card]
      omega
    have hcard_diff : (((Finset.univ : Finset (Option (ZMod p))).erase i) \ S).card + 2 ≤ p := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_U]
      omega
    have hprod_vDeg : (fun rv =>
        ∏ m ∈ ((Finset.univ : Finset (Option (ZMod p))).erase i) \ S, A m rv) ∈
        vDegSpan p (((Finset.univ : Finset (Option (ZMod p))).erase i) \ S).card :=
      prod_vDegSpan_one _ A (fun m _ => neg_slopeEval_shift_mem_vDegSpan_one m w)
    exact vDegSpan_le_allowed hcard_diff
      (mul_r_mem_vDegSpan (fun r => slopeEval i r * ∏ k ∈ S, B i k r) hprod_vDeg)

/-- Extracting explicit coefficients over allowed indices from membership in `allowedMahlerSubmodule p`. -/
lemma exists_coeffs_of_mem_allowedMahlerSubmodule
    {f : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p}
    (hf : f ∈ allowedMahlerSubmodule p) :
    ∃ c : Fin p × Fin p × Fin p × Fin p → ZMod p,
      (∀ idx, ¬ IsAllowedIdx p idx → c idx = 0) ∧
      ∀ r v, f (r, v) = ∑ idx : Fin p × Fin p × Fin p × Fin p, c idx * mahlerBasis p idx (r, v) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx₀, hallow, rfl⟩
    refine ⟨fun idx => if idx = idx₀ then 1 else 0, ?_, ?_⟩
    · intro idx hnot
      have hne : idx ≠ idx₀ := fun h => hnot (h ▸ hallow)
      simp [hne]
    · intro r v
      rw [Finset.sum_eq_single idx₀]
      · simp
      · intro idx _ hne; simp [hne]
      · simp
  · refine ⟨fun _ => 0, fun _ _ => rfl, fun _ _ => by simp⟩
  · rintro x y _ _ ⟨cx, hcx0, hcx⟩ ⟨cy, hcy0, hcy⟩
    refine ⟨fun idx => cx idx + cy idx, fun idx hnot => by simp [hcx0 idx hnot, hcy0 idx hnot],
      fun r v => ?_⟩
    simp only [Pi.add_apply, hcx r v, hcy r v, add_mul, Finset.sum_add_distrib]
  · rintro a x _ ⟨cx, hcx0, hcx⟩
    refine ⟨fun idx => a * cx idx, fun idx hnot => by simp [hcx0 idx hnot], fun r v => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hcx r v, Finset.mul_sum, mul_assoc]

end MahlerSpan

end MathDiscovery.SchinzelAllPrime
