import MathDiscovery.SchinzelAllPrime.ProjectivePlane
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# All-Prime Split Upper Bound for Schinzel's Conjecture (`p ≥ 2`, `r ≥ 3`)

This module proves, completely self-contained and uniformly for EVERY prime `p ≥ 2` and EVERY
rank `r ≥ 3`, that no product of `d_p = p (p² + p + 1)` `p`-primitive integral linear forms
in `r` variables can have fixed divisor divisible by `p ^ ((p + 1) ^ 2)`:

```lean
theorem split_upper_bound {p r : ℕ} [Fact p.Prime] (hr : 3 ≤ r)
    (L : Fin (p * (p ^ 2 + p + 1)) → (Fin r → ℤ))
    (hprim : ∀ k, ∃ i, ¬ (p : ℤ) ∣ L k i) :
    ∃ x : Fin r → ℤ, ¬ (p : ℤ) ^ ((p + 1) ^ 2) ∣ ∏ k, ∑ i, L k i * x i
```

## Proof Architecture
1. **Rank reduction (`r ≥ 4 → r = 3`)**: Since `d_p * (p - 1) = p^4 - p < p^r - 1`, there exists
   a nonzero vector `w ∈ (ZMod p)^r` not proportional to any `L k mod p`. Restricting to the
   hyperplane `ker w` gives `d_p` `p`-primitive linear forms in `r - 1` variables.
2. **Level-1 incidence balance**: Two elementary affine-plane descent bounds (`n < p ⟹ v_p = 0`,
   `n ≤ p ⟹ v_p ≤ 1`) force every point `P ∈ PG(2, p)` to have `≥ p(p + 1)` incident factors;
   double counting forces exact multiplicity `p` on every line of `PG(2, p)`.
3. **Affine concentration dichotomy**: At every point `P ∈ PG(2, p)`, either all `p` lifts of
   every line through `P` are distinct mod `p²` at `P` (`P` is *uniform*), or all `p` lifts of
   every line through `P` agree mod `p²` at `P` (`P` is *concentrated*).
4. **Projective-plane line contradiction**: The concentrated set `C` meets every line in `1` or
   `p + 1` points, hence contains a full line `M₀`. Normalizing the `p` lifts of `M₀` makes them
   agree mod `p²`, and their `p²`-difference vanishes at some `P* ∈ M₀`, causing a level-3
   collision over `P*` that yields a witness with `v_p = p² + 2p < (p + 1)²`.
-/

namespace MathDiscovery.SchinzelAllPrime

open Finset

section Helpers

variable {p : ℕ} [hp : Fact p.Prime]

/-- Casting an integer to `ZMod p` is nonzero iff `p` does not divide it. -/
lemma intCast_zmod_ne_zero_iff (a : ℤ) : (a : ZMod p) ≠ 0 ↔ ¬ (p : ℤ) ∣ a := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Coprime scaling preserves non-divisibility by `p ^ k`. -/
lemma dvd_pow_mul_iff_of_not_dvd {u a : ℤ} (hu : ¬ (p : ℤ) ∣ u) (k : ℕ) :
    (p : ℤ) ^ k ∣ u * a ↔ (p : ℤ) ^ k ∣ a := by
  constructor
  · intro h
    have hcop : IsCoprime ((p : ℤ) ^ k) u := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      exact (hp_int.coprime_iff_not_dvd.mpr hu).pow_left
    exact hcop.dvd_of_dvd_mul_left h
  · intro h; exact dvd_mul_of_dvd_right h u

/-- Multiplicativity of non-divisibility by `p ^ k` for products: if each factor `f j` is divisible
by `p ^ (e j)` and NOT by `p ^ (e j + 1)` (Wait: simpler—if `f j = p ^ (e j) * q j` with `¬ p ∣ q j`),
then `∏ j, f j` is NOT divisible by `p ^ (∑ j, e j + 1)`. -/
lemma not_dvd_pow_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (e : ι → ℕ)
    (hdecomp : ∀ j ∈ s, ∃ q : ℤ, ¬ (p : ℤ) ∣ q ∧ f j = (p : ℤ) ^ (e j) * q) :
    ¬ (p : ℤ) ^ ((∑ j ∈ s, e j) + 1) ∣ ∏ j ∈ s, f j := by
  choose q hq_ndvd hq_eq using hdecomp
  have hprod : (∏ j ∈ s, f j) =
      (p : ℤ) ^ (∑ j ∈ s, e j) * ∏ j ∈ s.attach, q j.1 j.2 := by
    rw [← Finset.prod_attach s f]
    have hrew : ∀ x ∈ s.attach, f x.1 = (p : ℤ) ^ (e x.1) * q x.1 x.2 :=
      fun x _ => hq_eq x.1 x.2
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    exact Finset.sum_attach s e
  rw [hprod, pow_succ]
  intro hdvd
  have hpos : (p : ℤ) ^ (∑ j ∈ s, e j) ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  have hp_dvd : (p : ℤ) ∣ ∏ j ∈ s.attach, q j.1 j.2 :=
    (mul_dvd_mul_iff_left hpos).mp hdvd
  have h0 : ((∏ j ∈ s.attach, q j.1 j.2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd
  rw [Int.cast_prod] at h0
  obtain ⟨⟨j, hj⟩, _, hqj0⟩ := Finset.prod_eq_zero_iff.mp h0
  exact hq_ndvd j hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hqj0)

/-- Number of points in `(ZMod p)²` where a non-constant affine linear form `a₁ u₁ + a₂ u₂ + b`
vanishes is exactly `p`. -/
lemma card_affine_line_zeros {a₁ a₂ b : ZMod p} (ha : a₁ ≠ 0 ∨ a₂ ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun u => a₁ * u.1 + a₂ * u.2 + b = 0)).card = p := by
  rcases ha with h1 | h2
  · have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun u => a₁ * u.1 + a₂ * u.2 + b = 0)).card = (Finset.univ : Finset (ZMod p)).card := by
      refine Finset.card_bij (fun u _ => u.2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ h2eq
        have he1 := (Finset.mem_filter.mp hu₁).2
        have he2 := (Finset.mem_filter.mp hu₂).2
        have hdiff : a₁ * (u₁.1 - u₂.1) = 0 := by rw [h2eq] at he1; linear_combination he1 - he2
        have h1eq : u₁.1 = u₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1)
        exact Prod.ext h1eq h2eq
      · intro y _
        refine ⟨(-a₁⁻¹ * (a₂ * y + b), y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        calc
          a₁ * (-a₁⁻¹ * (a₂ * y + b)) + a₂ * y + b
              = -(a₁ * a₁⁻¹) * (a₂ * y + b) + (a₂ * y + b) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ h1]; ring
    rw [hbij, Finset.card_univ, ZMod.card]
  · have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun u => a₁ * u.1 + a₂ * u.2 + b = 0)).card = (Finset.univ : Finset (ZMod p)).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ h1eq
        have he1 := (Finset.mem_filter.mp hu₁).2
        have he2 := (Finset.mem_filter.mp hu₂).2
        have hdiff : a₂ * (u₁.2 - u₂.2) = 0 := by rw [h1eq] at he1; linear_combination he1 - he2
        have h2eq : u₁.2 = u₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2)
        exact Prod.ext h1eq h2eq
      · intro x _
        refine ⟨(x, -a₂⁻¹ * (a₁ * x + b)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        calc
          a₁ * x + a₂ * (-a₂⁻¹ * (a₁ * x + b)) + b
              = -(a₂ * a₂⁻¹) * (a₁ * x + b) + (a₁ * x + b) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ h2]; ring
    rw [hbij, Finset.card_univ, ZMod.card]

/-- Two non-parallel affine lines in `(ZMod p)²` intersect in a unique point. -/
lemma exists_affine_intersection {a₁ a₂ b₁ c₁ c₂ b₂ : ZMod p}
    (hdet : a₁ * c₂ - a₂ * c₁ ≠ 0) :
    ∃ u : ZMod p × ZMod p,
      a₁ * u.1 + a₂ * u.2 + b₁ = 0 ∧ c₁ * u.1 + c₂ * u.2 + b₂ = 0 := by
  let d := a₁ * c₂ - a₂ * c₁
  refine ⟨(d⁻¹ * (a₂ * b₂ - c₂ * b₁), d⁻¹ * (c₁ * b₁ - a₁ * b₂)), ?_, ?_⟩
  · have h : d * (a₁ * (d⁻¹ * (a₂ * b₂ - c₂ * b₁)) + a₂ * (d⁻¹ * (c₁ * b₁ - a₁ * b₂)) + b₁) = 0 := by
      calc
        d * (a₁ * (d⁻¹ * (a₂ * b₂ - c₂ * b₁)) + a₂ * (d⁻¹ * (c₁ * b₁ - a₁ * b₂)) + b₁)
            = (d * d⁻¹) * (a₁ * (a₂ * b₂ - c₂ * b₁) + a₂ * (c₁ * b₁ - a₁ * b₂)) + d * b₁ := by ring
        _ = (a₁ * (a₂ * b₂ - c₂ * b₁) + a₂ * (c₁ * b₁ - a₁ * b₂)) + (a₁ * c₂ - a₂ * c₁) * b₁ := by
              rw [mul_inv_cancel₀ hdet, one_mul]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h).resolve_left hdet
  · have h : d * (c₁ * (d⁻¹ * (a₂ * b₂ - c₂ * b₁)) + c₂ * (d⁻¹ * (c₁ * b₁ - a₁ * b₂)) + b₂) = 0 := by
      calc
        d * (c₁ * (d⁻¹ * (a₂ * b₂ - c₂ * b₁)) + c₂ * (d⁻¹ * (c₁ * b₁ - a₁ * b₂)) + b₂)
            = (d * d⁻¹) * (c₁ * (a₂ * b₂ - c₂ * b₁) + c₂ * (c₁ * b₁ - a₁ * b₂)) + d * b₂ := by ring
        _ = (c₁ * (a₂ * b₂ - c₂ * b₁) + c₂ * (c₁ * b₁ - a₁ * b₂)) + (a₁ * c₂ - a₂ * c₁) * b₂ := by
              rw [mul_inv_cancel₀ hdet, one_mul]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h).resolve_left hdet

/-- **Affine Ceiling Lemma 1**: If fewer than `p` non-constant affine linear forms on `(ZMod p)²`
are given, there exists a point where NONE of them vanishes. -/
lemma exists_avoiding_affine_lines {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a₁ a₂ b : ι → ZMod p) (ha : ∀ j ∈ s, a₁ j ≠ 0 ∨ a₂ j ≠ 0) (hs : s.card < p) :
    ∃ u : ZMod p × ZMod p, ∀ j ∈ s, a₁ j * u.1 + a₂ j * u.2 + b j ≠ 0 := by
  -- Sum of multiplicities over `(ZMod p)²` is `p * s.card < p²`, so some `u` has count `0`.
  have hsum : (∑ u : ZMod p × ZMod p,
      (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card) = p * s.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ s, (∑ u : ZMod p × ZMod p,
        if a₁ j * u.1 + a₂ j * u.2 + b j = 0 then 1 else 0) = p := by
      intro j hj
      rw [← Finset.card_filter]
      exact card_affine_line_zeros (ha j hj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt : (∑ u : ZMod p × ZMod p,
      (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card) <
      ∑ _u : ZMod p × ZMod p, 1 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, mul_one]
    exact Nat.mul_lt_mul_of_pos_left hs hp.out.pos
  obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨u, fun j hj h0 => ?_⟩
  have hpos : 0 < (s.filter (fun k => a₁ k * u.1 + a₂ k * u.2 + b k = 0)).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h0⟩⟩
  omega

/-- **Affine Ceiling Lemma 2 (Integral Form)**: Given `s.card ≤ p` integral affine linear forms
`A j (u₁, u₂) = a₁ j * u₁ + a₂ j * u₂ + b j` with `(a₁ j, a₂ j) ≢ (0, 0) (mod p)`, either:
- there exists `(u₁, u₂) ∈ ℤ²` with `¬ (p : ℤ) ^ 2 ∣ ∏ j ∈ s, A j (u₁, u₂)`,
OR (which is impossible!) — in fact ALWAYS there exists `(u₁, u₂)` with `¬ (p : ℤ) ^ 2 ∣ ∏ j ∈ s, A j (u₁, u₂)`!
Moreover, if `s.card = p` and ANY two forms in `s` are NOT parallel (or coincide mod `p`), then
there even exists `(u₁, u₂)` with `¬ (p : ℤ) ∣ ∏ j ∈ s, A j (u₁, u₂)`! -/
lemma exists_affine_not_dvd_sq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a₁ a₂ b : ι → ℤ)
    (ha : ∀ j ∈ s, (a₁ j : ZMod p) ≠ 0 ∨ (a₂ j : ZMod p) ≠ 0)
    (hs : s.card ≤ p) :
    ∃ u₁ u₂ : ℤ, ¬ (p : ℤ) ^ 2 ∣ ∏ j ∈ s, (a₁ j * u₁ + a₂ j * u₂ + b j) := by
  -- Average count over `(ZMod p)²` is `s.card / p ≤ 1`, so some `u₀` has count `≤ 1`.
  have hsum : (∑ u : ZMod p × ZMod p,
      (s.filter (fun j => (a₁ j : ZMod p) * u.1 + (a₂ j : ZMod p) * u.2 + (b j : ZMod p) = 0)).card) =
      p * s.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ s, (∑ u : ZMod p × ZMod p,
        if (a₁ j : ZMod p) * u.1 + (a₂ j : ZMod p) * u.2 + (b j : ZMod p) = 0 then 1 else 0) = p := by
      intro j hj
      rw [← Finset.card_filter]
      exact card_affine_line_zeros (ha j hj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt : (∑ u : ZMod p × ZMod p,
      (s.filter (fun j => (a₁ j : ZMod p) * u.1 + (a₂ j : ZMod p) * u.2 + (b j : ZMod p) = 0)).card) <
      ∑ _u : ZMod p × ZMod p, 2 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
    have hp2 : 2 ≤ p := hp.out.two_le
    nlinarith
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_lt_of_sum_lt hlt
  let S₀ := s.filter (fun j => (a₁ j : ZMod p) * u₀.1 + (a₂ j : ZMod p) * u₀.2 + (b j : ZMod p) = 0)
  have hcard0 : S₀.card ≤ 1 := by dsimp only [S₀]; omega
  -- Lift `u₀` to integers `(U₁, U₂)` and search `u = (U₁ + p w₁, U₂ + p w₂)`.
  let U₁ : ℤ := (u₀.1.val : ℤ)
  let U₂ : ℤ := (u₀.2.val : ℤ)
  -- For `j ∈ S₀`, `a₁ j * U₁ + a₂ j * U₂ + b j` is divisible by `p`, write `= p * c j`.
  have hdvd0 : ∀ j ∈ S₀, (p : ℤ) ∣ a₁ j * U₁ + a₂ j * U₂ + b j := by
    intro j hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := (Finset.mem_filter.mp hj).2
    simpa [U₁, U₂] using h
  -- Since `S₀.card ≤ 1 < p`, pick `w : (ZMod p)²` avoiding all `j ∈ S₀` at level 2!
  have hlt_p : S₀.card < p := lt_of_le_of_lt hcard0 hp.out.one_lt
  obtain ⟨w, hw⟩ := exists_avoiding_affine_lines S₀
    (fun j => (a₁ j : ZMod p)) (fun j => (a₂ j : ZMod p))
    (fun j => (((a₁ j * U₁ + a₂ j * U₂ + b j) / p : ℤ) : ZMod p))
    (fun j hj => ha j (Finset.mem_filter.mp hj).1) hlt_p
  refine ⟨U₁ + p * (w.1.val : ℤ), U₂ + p * (w.2.val : ℤ), ?_⟩
  let e : ι → ℕ := fun j => if j ∈ S₀ then 1 else 0
  have hsum_e : (∑ j ∈ s, e j) ≤ 1 := by
    simp only [e, Finset.sum_boole, Nat.cast_id]
    have hsub : s.filter (fun j => j ∈ S₀) = S₀ := by
      ext j; simp [S₀]
    rw [hsub]; exact hcard0
  have hnot := not_dvd_pow_prod (p := p) s
    (fun j => a₁ j * (U₁ + p * (w.1.val : ℤ)) + a₂ j * (U₂ + p * (w.2.val : ℤ)) + b j) e (by
      intro j hj
      by_cases hj0 : j ∈ S₀
      · simp only [e, hj0, ↓reduceIte, pow_one]
        let c := (a₁ j * U₁ + a₂ j * U₂ + b j) / p
        have hc : (p : ℤ) * c = a₁ j * U₁ + a₂ j * U₂ + b j :=
          Int.mul_ediv_cancel' (hdvd0 j hj0)
        refine ⟨a₁ j * (w.1.val : ℤ) + a₂ j * (w.2.val : ℤ) + c, ?_, ?_⟩
        · rw [← intCast_zmod_ne_zero_iff]
          simpa [c] using hw j hj0
        · linear_combination -hc
      · simp only [e, hj0, ↓reduceIte, pow_zero, one_mul]
        refine ⟨a₁ j * (U₁ + p * (w.1.val : ℤ)) + a₂ j * (U₂ + p * (w.2.val : ℤ)) + b j, ?_, rfl⟩
        rw [← intCast_zmod_ne_zero_iff]
        have hne : (a₁ j : ZMod p) * u₀.1 + (a₂ j : ZMod p) * u₀.2 + (b j : ZMod p) ≠ 0 := by
          intro h0; exact hj0 (Finset.mem_filter.mpr ⟨hj, h0⟩)
        simpa [U₁, U₂, ZMod.natCast_self] using hne)
  intro h2
  exact hnot (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : (∑ j ∈ s, e j) + 1 ≤ 2)) h2)

/-- **Parallel/Disjoint Lemma for `p` affine lines**: If `s.card = p` non-constant affine linear
forms cover ALL of `(ZMod p)²` (no point avoids all of them), then ALL forms in `s` must be
pairwise parallel (proportional linear parts) AND pairwise distinct (distinct lines)! -/
lemma all_parallel_and_distinct_of_cover_card_p {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a₁ a₂ b : ι → ZMod p) (ha : ∀ j ∈ s, a₁ j ≠ 0 ∨ a₂ j ≠ 0) (hs : s.card = p)
    (hcov : ∀ u : ZMod p × ZMod p, ∃ j ∈ s, a₁ j * u.1 + a₂ j * u.2 + b j = 0) :
    (∀ j₁ ∈ s, ∀ j₂ ∈ s, a₁ j₁ * a₂ j₂ - a₂ j₁ * a₁ j₂ = 0) ∧
    (∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ →
      ∀ u : ZMod p × ZMod p,
        ¬ (a₁ j₁ * u.1 + a₂ j₁ * u.2 + b j₁ = 0 ∧ a₁ j₂ * u.1 + a₂ j₂ * u.2 + b j₂ = 0)) := by
  -- Every `u` has count `≥ 1` and the sum of counts over `(ZMod p)²` is `p * s.card = p²`.
  -- Hence every `u` has count `= 1`, so any two distinct lines in `s` are disjoint, hence parallel!
  have hsum : (∑ u : ZMod p × ZMod p,
      (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card) = p * p := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ s, (∑ u : ZMod p × ZMod p,
        if a₁ j * u.1 + a₂ j * u.2 + b j = 0 then 1 else 0) = p := by
      intro j hj
      rw [← Finset.card_filter]
      exact card_affine_line_zeros (ha j hj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hs, smul_eq_mul]
  have hge1 : ∀ u : ZMod p × ZMod p,
      1 ≤ (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card := by
    intro u
    obtain ⟨j, hj, h0⟩ := hcov u
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h0⟩⟩
  have heq1 : ∀ u : ZMod p × ZMod p,
      (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card = 1 := by
    have htot : (∑ u : ZMod p × ZMod p,
        ((s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card - 1)) = 0 := by
      have h1 : (∑ u : ZMod p × ZMod p,
          ((s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card - 1)) +
          (∑ _u : ZMod p × ZMod p, 1) =
          ∑ u : ZMod p × ZMod p,
            (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => Nat.sub_add_cancel (hge1 u))
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
        smul_eq_mul, mul_one] at h1
      omega
    intro u
    have h0 := (Finset.sum_eq_zero_iff.mp htot) u (Finset.mem_univ u)
    have h1 := hge1 u
    omega
  have hdisj : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ →
      ∀ u : ZMod p × ZMod p,
        ¬ (a₁ j₁ * u.1 + a₂ j₁ * u.2 + b j₁ = 0 ∧ a₁ j₂ * u.1 + a₂ j₂ * u.2 + b j₂ = 0) := by
    intro j₁ hj₁ j₂ hj₂ hne u ⟨h1, h2⟩
    have hle : 2 ≤ (s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0)).card := by
      have hpair : ({j₁, j₂} : Finset ι) ⊆ s.filter (fun j => a₁ j * u.1 + a₂ j * u.2 + b j = 0) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_filter.mpr ⟨hj₁, h1⟩
        · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨hj₂, h2⟩
      calc
        2 = ({j₁, j₂} : Finset ι).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hpair
    have := heq1 u
    omega
  refine ⟨?_, hdisj⟩
  intro j₁ hj₁ j₂ hj₂
  by_cases hne : j₁ = j₂
  · subst hne; ring
  · by_contra hdet
    obtain ⟨u, hu1, hu2⟩ := exists_affine_intersection hdet
    exact hdisj j₁ hj₁ j₂ hj₂ hne u ⟨hu1, hu2⟩

end Helpers

section TernaryUpperBound

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Ternary Split Upper Bound (`r = 3`, all primes `p ≥ 2`)**:
For any `d_p = p (p² + p + 1)` `p`-primitive ternary linear forms `L`, there exists `x : Fin 3 → ℤ`
whose product `∏ k, dot3 (L k) x` is NOT divisible by `p ^ ((p + 1) ^ 2)`. -/
theorem split_upper_bound_three
    (L : Fin (p * (p ^ 2 + p + 1)) → (Fin 3 → ℤ))
    (hprim : ∀ k, ∃ i, ¬ (p : ℤ) ∣ L k i) :
    ∃ x : Fin 3 → ℤ, ¬ (p : ℤ) ^ ((p + 1) ^ 2) ∣ ∏ k, dot3 (L k) x := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_contra hall
  push Not at hall
  -- Project each linear form `L k` to a line `projL k : P2 p`.
  let Lmod : Fin (p * (p ^ 2 + p + 1)) → (Fin 3 → ZMod p) := fun k i => (L k i : ZMod p)
  have hLmod_ne : ∀ k, Lmod k ≠ 0 := by
    intro k h0
    obtain ⟨i, hi⟩ := hprim k
    exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i))
  let projL : Fin (p * (p ^ 2 + p + 1)) → P2 p := fun k => P2.ofVec (Lmod k)
  -- For each point `P : P2 p`, `incIdx P` is the set of factor indices incident to `P`.
  let incIdx : P2 p → Finset (Fin (p * (p ^ 2 + p + 1))) :=
    fun P => Finset.univ.filter (fun k => P2.incident (projL k) P)
  -- For each line `M : P2 p`, `lineIdx M` is the set of factor indices with residue line `M`.
  let lineIdx : P2 p → Finset (Fin (p * (p ^ 2 + p + 1))) :=
    fun M => Finset.univ.filter (fun k => projL k = M)
  -- Key relation: `k ∈ incIdx P ↔ (p : ℤ) ∣ dot3 (L k) P.intVec`.
  have hinc_iff_dvd : ∀ P k, k ∈ incIdx P ↔ (p : ℤ) ∣ dot3 (L k) P.intVec := by
    intro P k
    dsimp only [incIdx]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, P2.incident]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdot : ((dot3 (L k) P.intVec : ℤ) : ZMod p) = dot3 (Lmod k) P.vec := by
      have h := (dot3_map (Int.castRingHom (ZMod p)) (L k) P.intVec).symm
      simpa only [Int.coe_castRingHom, P2.intVec_cast, Lmod] using h
    rw [hdot, ← P2.leadScalar_smul_ofVec (hLmod_ne k), dot3_smul_left]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left (P2.leadScalar_ne_zero (hLmod_ne k))
  -- Chart affine-form coefficients at `P` for `k ∈ incIdx P`:
  -- `dot3 (L k) (P.intVec + p (u₁ e₁ + u₂ e₂)) = p * (a₁ P k * u₁ + a₂ P k * u₂ + b P k)`.
  let a₁ : P2 p → Fin (p * (p ^ 2 + p + 1)) → ℤ := fun P k => dot3 (L k) (P.chart).e1
  let a₂ : P2 p → Fin (p * (p ^ 2 + p + 1)) → ℤ := fun P k => dot3 (L k) (P.chart).e2
  let b : P2 p → Fin (p * (p ^ 2 + p + 1)) → ℤ := fun P k => (dot3 (L k) P.intVec) / p
  have hchart_eval : ∀ P k (u₁ u₂ : ℤ), k ∈ incIdx P →
      dot3 (L k) (P.intVec + (p * u₁) • (P.chart).e1 + (p * u₂) • (P.chart).e2) =
        (p : ℤ) * (a₁ P k * u₁ + a₂ P k * u₂ + b P k) := by
    intro P k u₁ u₂ hk
    have hd := (hinc_iff_dvd P k).mp hk
    have hb : (p : ℤ) * b P k = dot3 (L k) P.intVec := Int.mul_ediv_cancel' hd
    simp only [dot3_add_right, dot3_smul_right, a₁, a₂]
    linear_combination -hb
  have hchart_noninc : ∀ P k (u₁ u₂ : ℤ), k ∉ incIdx P →
      ¬ (p : ℤ) ∣ dot3 (L k) (P.intVec + (p * u₁) • (P.chart).e1 + (p * u₂) • (P.chart).e2) := by
    intro P k u₁ u₂ hk hdvd
    apply hk
    rw [hinc_iff_dvd]
    rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right] at hdvd
    have h1 : (p : ℤ) ∣ p * u₁ * dot3 (L k) (P.chart).e1 := ⟨u₁ * dot3 (L k) (P.chart).e1, by ring⟩
    have h2 : (p : ℤ) ∣ p * u₂ * dot3 (L k) (P.chart).e2 := ⟨u₂ * dot3 (L k) (P.chart).e2, by ring⟩
    have h12 : (p : ℤ) ∣ dot3 (L k) P.intVec + p * u₁ * dot3 (L k) (P.chart).e1 :=
      (dvd_add_left h2).mp hdvd
    exact (dvd_add_left h1).mp h12
  -- For `k ∈ incIdx P`, `(a₁ P k, a₂ P k) mod p = leadScalar (Lmod k) • localSlope P (projL k) ≠ (0, 0)`!
  have ha_eq_slope : ∀ P k,
      ((a₁ P k : ZMod p), (a₂ P k : ZMod p)) =
        (P2.leadScalar (Lmod k) * (P2.localSlope P (projL k)).1,
         P2.leadScalar (Lmod k) * (P2.localSlope P (projL k)).2) := by
    intro P k
    have h1 : (a₁ P k : ZMod p) = dot3 (Lmod k) (fun i => ((P.chart).e1 i : ZMod p)) := by
      have h := (dot3_map (Int.castRingHom (ZMod p)) (L k) (P.chart).e1).symm
      simpa only [Int.coe_castRingHom, a₁, Lmod] using h
    have h2 : (a₂ P k : ZMod p) = dot3 (Lmod k) (fun i => ((P.chart).e2 i : ZMod p)) := by
      have h := (dot3_map (Int.castRingHom (ZMod p)) (L k) (P.chart).e2).symm
      simpa only [Int.coe_castRingHom, a₂, Lmod] using h
    conv_lhs =>
      rw [h1, h2, ← P2.leadScalar_smul_ofVec (hLmod_ne k), dot3_smul_left, dot3_smul_left]
    rfl
  have ha_nz : ∀ P k, k ∈ incIdx P → (a₁ P k : ZMod p) ≠ 0 ∨ (a₂ P k : ZMod p) ≠ 0 := by
    intro P k hk
    have hinc : P2.incident (projL k) P := (Finset.mem_filter.mp hk).2
    have hne_s : P2.localSlope P (projL k) ≠ (0, 0) := by
      obtain ⟨s, hs⟩ := (P2.linesThroughEquiv P).surjective ⟨projL k, hinc⟩
      have hL : projL k = P2.lineOfSlope P s := (congrArg Subtype.val hs).symm
      rw [hL, P2.localSlope_lineOfSlope]
      intro h0
      have hc := P2.lineOfSlopeScalar_ne_zero P s
      rcases P2.canonSlope_ne_zero s with h1 | h2
      · exact h1 ((mul_eq_zero.mp (Prod.mk.inj h0).1).resolve_left hc)
      · exact h2 ((mul_eq_zero.mp (Prod.mk.inj h0).2).resolve_left hc)
    have hlead : P2.leadScalar (Lmod k) ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k)
    have hpair := ha_eq_slope P k
    by_contra h
    push Not at h
    have h01 : (P2.localSlope P (projL k)).1 = 0 :=
      (mul_eq_zero.mp (by rw [← (Prod.mk.inj hpair).1]; exact h.1)).resolve_left hlead
    have h02 : (P2.localSlope P (projL k)).2 = 0 :=
      (mul_eq_zero.mp (by rw [← (Prod.mk.inj hpair).2]; exact h.2)).resolve_left hlead
    exact hne_s (Prod.ext h01 h02)
  -- Two incident factors at `P` have proportional `(a₁, a₂) mod p` iff they share the same `projL`!
  have hdet_zero_iff : ∀ P k₁ k₂, k₁ ∈ incIdx P → k₂ ∈ incIdx P →
      ((a₁ P k₁ : ZMod p) * (a₂ P k₂ : ZMod p) - (a₂ P k₁ : ZMod p) * (a₁ P k₂ : ZMod p) = 0 ↔
        projL k₁ = projL k₂) := by
    intro P k₁ k₂ hk₁ hk₂
    have h1 := ha_eq_slope P k₁
    have h2 := ha_eq_slope P k₂
    have hl1 : P2.leadScalar (Lmod k₁) ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₁)
    have hl2 : P2.leadScalar (Lmod k₂) ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₂)
    have hinc1 : P2.incident (projL k₁) P := (Finset.mem_filter.mp hk₁).2
    have hinc2 : P2.incident (projL k₂) P := (Finset.mem_filter.mp hk₂).2
    obtain ⟨s₁, hs₁⟩ := (P2.linesThroughEquiv P).surjective ⟨projL k₁, hinc1⟩
    obtain ⟨s₂, hs₂⟩ := (P2.linesThroughEquiv P).surjective ⟨projL k₂, hinc2⟩
    have hL1 : projL k₁ = P2.lineOfSlope P s₁ := (congrArg Subtype.val hs₁).symm
    have hL2 : projL k₂ = P2.lineOfSlope P s₂ := (congrArg Subtype.val hs₂).symm
    have hc1 : P2.lineOfSlopeScalar P s₁ ≠ 0 := P2.lineOfSlopeScalar_ne_zero P s₁
    have hc2 : P2.lineOfSlopeScalar P s₂ ≠ 0 := P2.lineOfSlopeScalar_ne_zero P s₂
    rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2,
      hL1, hL2, P2.localSlope_lineOfSlope, P2.localSlope_lineOfSlope]
    have hfac :
        P2.leadScalar (Lmod k₁) * (P2.lineOfSlopeScalar P s₁ * (P2.canonSlope s₁).1) *
            (P2.leadScalar (Lmod k₂) * (P2.lineOfSlopeScalar P s₂ * (P2.canonSlope s₂).2)) -
          P2.leadScalar (Lmod k₁) * (P2.lineOfSlopeScalar P s₁ * (P2.canonSlope s₁).2) *
            (P2.leadScalar (Lmod k₂) * (P2.lineOfSlopeScalar P s₂ * (P2.canonSlope s₂).1)) =
        (P2.leadScalar (Lmod k₁) * P2.leadScalar (Lmod k₂) *
          P2.lineOfSlopeScalar P s₁ * P2.lineOfSlopeScalar P s₂) *
          ((P2.canonSlope s₁).1 * (P2.canonSlope s₂).2 -
           (P2.canonSlope s₁).2 * (P2.canonSlope s₂).1) := by ring
    rw [hfac]
    have hsc_ne : P2.leadScalar (Lmod k₁) * P2.leadScalar (Lmod k₂) *
        P2.lineOfSlopeScalar P s₁ * P2.lineOfSlopeScalar P s₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hl1 hl2) hc1) hc2
    rw [mul_eq_zero, or_iff_right hsc_ne]
    constructor
    · intro hdet
      have hs_eq : s₁ = s₂ := by
        cases s₁ with
        | none =>
          cases s₂ with
          | none => rfl
          | some t => simp [P2.canonSlope] at hdet
        | some t₁ =>
          cases s₂ with
          | none => simp [P2.canonSlope] at hdet
          | some t₂ =>
            simp [P2.canonSlope] at hdet
            exact congrArg some (sub_eq_zero.mp hdet)
      rw [hs_eq]
    · intro heq
      have hs_eq : s₁ = s₂ := by
        apply (P2.linesThroughEquiv P).injective
        exact Subtype.ext heq
      rw [hs_eq]; ring
  -- Local valuation transfer at `P`: for ANY `(u₁, u₂) ∈ ℤ²`, `p ^ ((p + 1)^2 - (incIdx P).card)`
  -- divides `∏ k ∈ incIdx P, (a₁ P k * u₁ + a₂ P k * u₂ + b P k)`!
  have hlocal_dvd : ∀ P (u₁ u₂ : ℤ),
      (p : ℤ) ^ ((p + 1) ^ 2) ∣
        (p : ℤ) ^ (incIdx P).card * ∏ k ∈ incIdx P, (a₁ P k * u₁ + a₂ P k * u₂ + b P k) := by
    intro P u₁ u₂
    let x := P.intVec + (p * u₁) • (P.chart).e1 + (p * u₂) • (P.chart).e2
    have hx := hall x
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => k ∈ incIdx P)] at hx
    have hfil : Finset.univ.filter (fun k => k ∈ incIdx P) = incIdx P := by ext k; simp
    rw [hfil] at hx
    have hnon_ndvd : ¬ (p : ℤ) ∣
        ∏ k ∈ Finset.univ.filter (fun k => k ∉ incIdx P), dot3 (L k) x := by
      intro hd
      have h0 : ((∏ k ∈ Finset.univ.filter (fun k => k ∉ incIdx P), dot3 (L k) x : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [Int.cast_prod] at h0
      obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact hchart_noninc P k u₁ u₂ (Finset.mem_filter.mp hk).2
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk0)
    have hinc_dvd : (p : ℤ) ^ ((p + 1) ^ 2) ∣ ∏ k ∈ incIdx P, dot3 (L k) x := by
      rw [mul_comm] at hx
      exact (dvd_pow_mul_iff_of_not_dvd hnon_ndvd _).mp hx
    have heval : (∏ k ∈ incIdx P, dot3 (L k) x) =
        (p : ℤ) ^ (incIdx P).card * ∏ k ∈ incIdx P, (a₁ P k * u₁ + a₂ P k * u₂ + b P k) := by
      rw [Finset.prod_congr rfl (fun k hk => hchart_eval P k u₁ u₂ hk),
        Finset.prod_mul_distrib, Finset.prod_const]
    rwa [← heval]
  -- STEP 2A: Every point `P` has `(incIdx P).card ≥ p * (p + 1)`.
  have hinc_ge : ∀ P : P2 p, p * (p + 1) ≤ (incIdx P).card := by
    intro P
    by_contra hlt
    have hle : (incIdx P).card ≤ p * (p + 1) - 1 := by omega
    -- Average count of vanishing affine forms over `(ZMod p)²` is `(incIdx P).card / p < p + 1`,
    -- so some `u₀ : (ZMod p)²` has count `≤ p`.
    have hsum : (∑ u : ZMod p × ZMod p,
        ((incIdx P).filter (fun k =>
          (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0)).card) =
        p * (incIdx P).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ incIdx P, (∑ u : ZMod p × ZMod p,
          if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) = p := by
        intro k hk
        rw [← Finset.card_filter]
        exact card_affine_line_zeros (ha_nz P k hk)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_lt : (∑ u : ZMod p × ZMod p,
        ((incIdx P).filter (fun k =>
          (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0)).card) <
        ∑ _u : ZMod p × ZMod p, (p + 1) := by
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
      nlinarith
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_lt_of_sum_lt hsum_lt
    let S₀ := (incIdx P).filter (fun k =>
      (a₁ P k : ZMod p) * u₀.1 + (a₂ P k : ZMod p) * u₀.2 + (b P k : ZMod p) = 0)
    have hS₀_le : S₀.card ≤ p := by dsimp only [S₀]; omega
    let U₁ : ℤ := (u₀.1.val : ℤ)
    let U₂ : ℤ := (u₀.2.val : ℤ)
    have hdvd0 : ∀ k ∈ S₀, (p : ℤ) ∣ a₁ P k * U₁ + a₂ P k * U₂ + b P k := by
      intro k hk
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [U₁, U₂] using (Finset.mem_filter.mp hk).2
    -- Apply Affine Ceiling Lemma 2 to `S₀` (`S₀.card ≤ p`): find `(w₁, w₂)` with `¬ p² ∣ ∏_{k ∈ S₀} B_k(w)`.
    obtain ⟨w₁, w₂, hw⟩ := exists_affine_not_dvd_sq (p := p) S₀ (a₁ P) (a₂ P)
      (fun k => (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p)
      (fun k hk => ha_nz P k (Finset.mem_filter.mp hk).1) hS₀_le
    -- Evaluate `hlocal_dvd P (U₁ + p w₁) (U₂ + p w₂)`:
    have hd := hlocal_dvd P (U₁ + p * w₁) (U₂ + p * w₂)
    rw [← Finset.prod_filter_mul_prod_filter_not (incIdx P) (fun k => k ∈ S₀)] at hd
    have hfil : (incIdx P).filter (fun k => k ∈ S₀) = S₀ := by ext k; simp [S₀]
    rw [hfil] at hd
    have hrest_ndvd : ¬ (p : ℤ) ∣ ∏ k ∈ (incIdx P).filter (fun k => k ∉ S₀),
        (a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k) := by
      intro hd'
      have h0 : ((∏ k ∈ (incIdx P).filter (fun k => k ∉ S₀),
          (a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
      rw [Int.cast_prod] at h0
      obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp h0
      obtain ⟨hk_inc, hk_not⟩ := Finset.mem_filter.mp hk
      apply hk_not
      refine Finset.mem_filter.mpr ⟨hk_inc, ?_⟩
      simpa [U₁, U₂, ZMod.natCast_self] using hk0
    have hS₀_eval : (∏ k ∈ S₀, (a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k)) =
        (p : ℤ) ^ S₀.card *
          ∏ k ∈ S₀, (a₁ P k * w₁ + a₂ P k * w₂ + (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p) := by
      have hterm : ∀ k ∈ S₀,
          a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k =
            (p : ℤ) * (a₁ P k * w₁ + a₂ P k * w₂ + (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p) := by
        intro k hk
        have hc := Int.mul_ediv_cancel' (hdvd0 k hk)
        linear_combination -hc
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hS₀_eval] at hd
    have hrearr : (p : ℤ) ^ (incIdx P).card *
        (((p : ℤ) ^ S₀.card *
            ∏ k ∈ S₀, (a₁ P k * w₁ + a₂ P k * w₂ + (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p)) *
          ∏ k ∈ (incIdx P).filter (fun k => k ∉ S₀),
            (a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k)) =
        (∏ k ∈ (incIdx P).filter (fun k => k ∉ S₀),
            (a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k)) *
          ((p : ℤ) ^ ((incIdx P).card + S₀.card) *
            ∏ k ∈ S₀, (a₁ P k * w₁ + a₂ P k * w₂ + (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p)) := by
      rw [pow_add]; ring
    rw [hrearr] at hd
    have hd2 := (dvd_pow_mul_iff_of_not_dvd hrest_ndvd _).mp hd
    have hexp : (incIdx P).card + S₀.card + 2 ≤ (p + 1) ^ 2 := by nlinarith
    have hd3 := dvd_trans (pow_dvd_pow (p : ℤ) hexp) hd2
    rw [pow_add] at hd3
    have hpos : (p : ℤ) ^ ((incIdx P).card + S₀.card) ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    exact hw ((mul_dvd_mul_iff_left hpos).mp hd3)
  -- STEP 2B: Double counting forces `(incIdx P).card = p * (p + 1)` for EVERY `P`,
  -- and `(lineIdx M).card = p` for EVERY `M`!
  have hsum_inc : (∑ P : P2 p, (incIdx P).card) = (p ^ 2 + p + 1) * (p * (p + 1)) := by
    simp_rw [incIdx, Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin (p * (p ^ 2 + p + 1)),
        (∑ P : P2 p, if P2.incident (projL k) P then 1 else 0) = p + 1 := by
      intro k
      rw [← Finset.card_filter]
      exact P2.card_ptsOn (projL k)
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hinc_eq : ∀ P : P2 p, (incIdx P).card = p * (p + 1) := by
    have htot : (∑ P : P2 p, ((incIdx P).card - p * (p + 1))) = 0 := by
      have h1 : (∑ P : P2 p, ((incIdx P).card - p * (p + 1))) +
          (∑ _P : P2 p, p * (p + 1)) = ∑ P : P2 p, (incIdx P).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun P _ => Nat.sub_add_cancel (hinc_ge P))
      rw [hsum_inc, Finset.sum_const, Finset.card_univ, P2.card_P2, smul_eq_mul] at h1
      omega
    intro P
    have h0 := (Finset.sum_eq_zero_iff.mp htot) P (Finset.mem_univ P)
    have hge := hinc_ge P
    omega
  have hline_eq : ∀ M : P2 p, (lineIdx M).card = p := by
    intro M
    -- Sum `(incIdx P).card` over `P ∈ ptsOn M`: LHS = `(p + 1) * p * (p + 1)`,
    -- RHS = `p * (lineIdx M).card + d`.
    have hlhs : (∑ P ∈ P2.ptsOn M, (incIdx P).card) = (p + 1) * (p * (p + 1)) := by
      rw [Finset.sum_congr rfl (fun P _ => hinc_eq P), Finset.sum_const, P2.card_ptsOn, smul_eq_mul]
    have hrhs : (∑ P ∈ P2.ptsOn M, (incIdx P).card) =
        p * (lineIdx M).card + p * (p ^ 2 + p + 1) := by
      simp_rw [incIdx, Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin (p * (p ^ 2 + p + 1)),
          (∑ P ∈ P2.ptsOn M, if P2.incident (projL k) P then 1 else 0) =
            if projL k = M then p + 1 else 1 := by
        intro k
        split_ifs with hk
        · subst hk
          have hall_in : ∀ P ∈ P2.ptsOn (projL k),
              (if P2.incident (projL k) P then (1 : ℕ) else 0) = 1 := fun P hP => by
            simp only [(Finset.mem_filter.mp hP).2, ↓reduceIte]
          rw [Finset.sum_congr rfl hall_in, Finset.sum_const, P2.card_ptsOn, smul_eq_mul, mul_one]
        · obtain ⟨P₀, ⟨h1, h2⟩, huniq⟩ := P2.exists_unique_intersection (Ne.symm hk)
          rw [Finset.sum_eq_single P₀]
          · simp only [h2, ↓reduceIte]
          · intro P hP hne
            have hnot : ¬ P2.incident (projL k) P := fun hinc => hne (huniq P ⟨(Finset.mem_filter.mp hP).2, hinc⟩)
            simp only [hnot, ↓reduceIte]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hnot
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      have hsplit : (∑ k : Fin (p * (p ^ 2 + p + 1)), if projL k = M then p + 1 else 1) =
          (∑ k : Fin (p * (p ^ 2 + p + 1)), if projL k = M then p else 0) +
          (∑ _k : Fin (p * (p ^ 2 + p + 1)), 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> omega)
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hpart : (∑ k : Fin (p * (p ^ 2 + p + 1)), if projL k = M then p else 0) =
          p * (lineIdx M).card := by
        rw [← Finset.sum_filter]
        change (∑ _k ∈ lineIdx M, p) = p * (lineIdx M).card
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hpart]
    have heq : p * (lineIdx M).card + p * (p ^ 2 + p + 1) = (p + 1) * (p * (p + 1)) :=
      hrhs.symm.trans hlhs
    have hp_pos : 0 < p := hp.out.pos
    nlinarith
  -- STEP 3: Level-2 local analysis at every point `P : P2 p`.
  -- Define `multAt P u` = number of `k ∈ incIdx P` vanishing at `u : (ZMod p)²` mod `p`.
  let multSet : P2 p → (ZMod p × ZMod p) → Finset (Fin (p * (p ^ 2 + p + 1))) :=
    fun P u => (incIdx P).filter (fun k =>
      (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0)
  -- Claim 3A: `p ≤ (multSet P u).card` for EVERY `P` and EVERY `u : (ZMod p)²`!
  have hmult_ge : ∀ P u, p ≤ (multSet P u).card := by
    intro P u
    by_contra hlt
    have hlt_p : (multSet P u).card < p := by omega
    let U₁ : ℤ := (u.1.val : ℤ)
    let U₂ : ℤ := (u.2.val : ℤ)
    have hdvd0 : ∀ k ∈ multSet P u, (p : ℤ) ∣ a₁ P k * U₁ + a₂ P k * U₂ + b P k := by
      intro k hk
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [U₁, U₂] using (Finset.mem_filter.mp hk).2
    obtain ⟨w, hw⟩ := exists_avoiding_affine_lines (multSet P u)
      (fun k => (a₁ P k : ZMod p)) (fun k => (a₂ P k : ZMod p))
      (fun k => (((a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p : ℤ) : ZMod p))
      (fun k hk => ha_nz P k (Finset.mem_filter.mp hk).1) hlt_p
    let w₁ : ℤ := (w.1.val : ℤ)
    let w₂ : ℤ := (w.2.val : ℤ)
    have hd := hlocal_dvd P (U₁ + p * w₁) (U₂ + p * w₂)
    -- Every `k ∈ multSet P u` has exact valuation `1`, every `k ∈ incIdx P \ multSet P u` has valuation `0`!
    let e : Fin (p * (p ^ 2 + p + 1)) → ℕ := fun k => if k ∈ multSet P u then 1 else 0
    have hsum_e : (∑ k ∈ incIdx P, e k) = (multSet P u).card := by
      simp only [e, Finset.sum_boole, Nat.cast_id]
      congr 1; ext k; simp [multSet]
    have hnot := not_dvd_pow_prod (p := p) (incIdx P)
      (fun k => a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k) e (by
        intro k hk
        by_cases hk0 : k ∈ multSet P u
        · simp only [e, hk0, ↓reduceIte, pow_one]
          let c := (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p
          have hc := Int.mul_ediv_cancel' (hdvd0 k hk0)
          refine ⟨a₁ P k * w₁ + a₂ P k * w₂ + c, ?_, ?_⟩
          · rw [← intCast_zmod_ne_zero_iff]; simpa [w₁, w₂, c] using hw k hk0
          · linear_combination -hc
        · simp only [e, hk0, ↓reduceIte, pow_zero, one_mul]
          refine ⟨a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k, ?_, rfl⟩
          rw [← intCast_zmod_ne_zero_iff]
          have hne : (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) ≠ 0 := by
            intro h0; exact hk0 (Finset.mem_filter.mpr ⟨hk, h0⟩)
          simpa [U₁, U₂, ZMod.natCast_self] using hne)
    rw [hsum_e] at hnot
    have hexp : (incIdx P).card + ((multSet P u).card + 1) ≤ (p + 1) ^ 2 := by
      rw [hinc_eq P]; nlinarith
    have hd2 := dvd_trans (pow_dvd_pow (p : ℤ) hexp) hd
    rw [pow_add] at hd2
    have hpos : (p : ℤ) ^ (incIdx P).card ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    exact hnot ((mul_dvd_mul_iff_left hpos).mp hd2)
  -- Claim 3B: Whenever `(multSet P u₀).card = p`, ALL `p` factors in `multSet P u₀` share ONE
  -- residue line `M`, hence `multSet P u₀ = lineIdx M`!
  have hcard_p_single_line : ∀ P u₀, (multSet P u₀).card = p →
      ∃ M : P2 p, P2.incident M P ∧ multSet P u₀ = lineIdx M := by
    intro P u₀ hcard
    let U₁ : ℤ := (u₀.1.val : ℤ)
    let U₂ : ℤ := (u₀.2.val : ℤ)
    have hdvd0 : ∀ k ∈ multSet P u₀, (p : ℤ) ∣ a₁ P k * U₁ + a₂ P k * U₂ + b P k := by
      intro k hk
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [U₁, U₂] using (Finset.mem_filter.mp hk).2
    -- Every `w : (ZMod p)²` MUST be killed by at least one `k ∈ multSet P u₀` at level 2
    -- (otherwise valuation at `(U + p w)` is `(p² + p) + p = p² + 2p < (p + 1)²`!).
    have hcov : ∀ w : ZMod p × ZMod p, ∃ k ∈ multSet P u₀,
        (a₁ P k : ZMod p) * w.1 + (a₂ P k : ZMod p) * w.2 +
          (((a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p : ℤ) : ZMod p) = 0 := by
      intro w
      by_contra hnone
      push Not at hnone
      let w₁ : ℤ := (w.1.val : ℤ)
      let w₂ : ℤ := (w.2.val : ℤ)
      have hd := hlocal_dvd P (U₁ + p * w₁) (U₂ + p * w₂)
      let e : Fin (p * (p ^ 2 + p + 1)) → ℕ := fun k => if k ∈ multSet P u₀ then 1 else 0
      have hsum_e : (∑ k ∈ incIdx P, e k) = p := by
        simp only [e, Finset.sum_boole, Nat.cast_id]
        have hsub : (incIdx P).filter (fun k => k ∈ multSet P u₀) = multSet P u₀ := by
          ext k; simp [multSet]
        rw [hsub, hcard]
      have hnot := not_dvd_pow_prod (p := p) (incIdx P)
        (fun k => a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k) e (by
          intro k hk
          by_cases hk0 : k ∈ multSet P u₀
          · simp only [e, hk0, ↓reduceIte, pow_one]
            let c := (a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p
            have hc := Int.mul_ediv_cancel' (hdvd0 k hk0)
            refine ⟨a₁ P k * w₁ + a₂ P k * w₂ + c, ?_, ?_⟩
            · rw [← intCast_zmod_ne_zero_iff]; simpa [w₁, w₂, c] using hnone k hk0
            · linear_combination -hc
          · simp only [e, hk0, ↓reduceIte, pow_zero, one_mul]
            refine ⟨a₁ P k * (U₁ + p * w₁) + a₂ P k * (U₂ + p * w₂) + b P k, ?_, rfl⟩
            rw [← intCast_zmod_ne_zero_iff]
            have hne : (a₁ P k : ZMod p) * u₀.1 + (a₂ P k : ZMod p) * u₀.2 + (b P k : ZMod p) ≠ 0 := by
              intro h0; exact hk0 (Finset.mem_filter.mpr ⟨hk, h0⟩)
            simpa [U₁, U₂, ZMod.natCast_self] using hne)
      rw [hsum_e] at hnot
      have hexp : (incIdx P).card + (p + 1) = (p + 1) ^ 2 := by rw [hinc_eq P]; ring
      rw [← hexp, pow_add] at hd
      have hpos : (p : ℤ) ^ (incIdx P).card ≠ 0 :=
        pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
      exact hnot ((mul_dvd_mul_iff_left hpos).mp hd)
    -- Apply `all_parallel_and_distinct_of_cover_card_p`: all `k ∈ multSet P u₀` are pairwise parallel!
    have hpar := (all_parallel_and_distinct_of_cover_card_p (multSet P u₀)
      (fun k => (a₁ P k : ZMod p)) (fun k => (a₂ P k : ZMod p))
      (fun k => (((a₁ P k * U₁ + a₂ P k * U₂ + b P k) / p : ℤ) : ZMod p))
      (fun k hk => ha_nz P k (Finset.mem_filter.mp hk).1) hcard hcov).1
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact hp.out.pos)
    let M := projL k₀
    have hMP : P2.incident M P := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀).1).2
    have hsub : multSet P u₀ ⊆ lineIdx M := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (hdet_zero_iff P k k₀ (Finset.mem_filter.mp hk).1
        (Finset.mem_filter.mp hk₀).1).mp (hpar k hk k₀ hk₀)
    have heq_set : multSet P u₀ = lineIdx M :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hline_eq M])
    exact ⟨M, hMP, heq_set⟩
  -- Helper: two factors `k₁, k₂ ∈ lineIdx M` (with `incident M P`) define the same affine line at `P`
  -- iff they vanish at some common point `u`, equivalently iff their normalized constants agree.
  let sameLineAt : P2 p → Fin (p * (p ^ 2 + p + 1)) → Fin (p * (p ^ 2 + p + 1)) → Prop :=
    fun P k₁ k₂ => ∀ u : ZMod p × ZMod p,
      ((a₁ P k₁ : ZMod p) * u.1 + (a₂ P k₁ : ZMod p) * u.2 + (b P k₁ : ZMod p) = 0 ↔
       (a₁ P k₂ : ZMod p) * u.1 + (a₂ P k₂ : ZMod p) * u.2 + (b P k₂ : ZMod p) = 0)
  have hsame_of_common : ∀ P M k₁ k₂, P2.incident M P → k₁ ∈ lineIdx M → k₂ ∈ lineIdx M →
      (∃ u : ZMod p × ZMod p,
        (a₁ P k₁ : ZMod p) * u.1 + (a₂ P k₁ : ZMod p) * u.2 + (b P k₁ : ZMod p) = 0 ∧
        (a₁ P k₂ : ZMod p) * u.1 + (a₂ P k₂ : ZMod p) * u.2 + (b P k₂ : ZMod p) = 0) →
      sameLineAt P k₁ k₂ := by
    intro P M k₁ k₂ hMP hk₁ hk₂ ⟨u₀, hu1, hu2⟩ u
    have heqM1 : projL k₁ = M := (Finset.mem_filter.mp hk₁).2
    have heqM2 : projL k₂ = M := (Finset.mem_filter.mp hk₂).2
    have hs1 := ha_eq_slope P k₁
    have hs2 := ha_eq_slope P k₂
    let c₁ := P2.leadScalar (Lmod k₁)
    let c₂ := P2.leadScalar (Lmod k₂)
    have hc1 : c₁ ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₁)
    have hc2 : c₂ ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₂)
    let s := P2.localSlope P M
    have ha11 : (a₁ P k₁ : ZMod p) = c₁ * s.1 := by rw [(Prod.mk.inj hs1).1, heqM1]
    have ha12 : (a₂ P k₁ : ZMod p) = c₁ * s.2 := by rw [(Prod.mk.inj hs1).2, heqM1]
    have ha21 : (a₁ P k₂ : ZMod p) = c₂ * s.1 := by rw [(Prod.mk.inj hs2).1, heqM2]
    have ha22 : (a₂ P k₂ : ZMod p) = c₂ * s.2 := by rw [(Prod.mk.inj hs2).2, heqM2]
    rw [ha11, ha12] at hu1 ⊢
    rw [ha21, ha22] at hu2 ⊢
    have hrel : c₂ * (c₁ * s.1 * u.1 + c₁ * s.2 * u.2 + (b P k₁ : ZMod p)) =
        c₁ * (c₂ * s.1 * u.1 + c₂ * s.2 * u.2 + (b P k₂ : ZMod p)) := by
      linear_combination c₂ * hu1 - c₁ * hu2
    constructor
    · intro h1; rw [h1, mul_zero] at hrel; exact (mul_eq_zero.mp hrel.symm).resolve_left hc1
    · intro h2; rw [h2, mul_zero] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hc2
  -- Define the set of **concentrated** points `C : Finset (P2 p)`:
  -- `P ∈ C ↔ ∃ u₀, (multSet P u₀).card = p` (equivalently `¬ ∀ u, (multSet P u).card = p + 1`).
  let isConc : P2 p → Prop := fun P => ∃ u₀ : ZMod p × ZMod p, (multSet P u₀).card = p
  -- STEP 3C: Dichotomy at every point `P`:
  -- (i) If `¬ isConc P` (uniform), then for EVERY `M ∈ linesThrough P` and distinct `k₁ ≠ k₂ ∈ lineIdx M`,
  --     `¬ sameLineAt P k₁ k₂`!
  have huniform_distinct : ∀ P, ¬ isConc P →
      ∀ M, P2.incident M P → ∀ k₁ ∈ lineIdx M, ∀ k₂ ∈ lineIdx M, k₁ ≠ k₂ → ¬ sameLineAt P k₁ k₂ := by
    intro P hnot M hMP k₁ hk₁ k₂ hk₂ hne hsame
    -- First show `(multSet P u).card = p + 1` for EVERY `u`!
    have hsum_m : (∑ u : ZMod p × ZMod p, (multSet P u).card) = p ^ 2 * (p + 1) := by
      simp_rw [multSet, Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ incIdx P, (∑ u : ZMod p × ZMod p,
          if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) = p := by
        intro k hk
        rw [← Finset.card_filter]
        exact card_affine_line_zeros (ha_nz P k hk)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hinc_eq P, smul_eq_mul]; ring
    have hge_p1 : ∀ u, p + 1 ≤ (multSet P u).card := by
      intro u
      have hge := hmult_ge P u
      have hne_p : (multSet P u).card ≠ p := fun h => hnot ⟨u, h⟩
      omega
    have heq_p1 : ∀ u, (multSet P u).card = p + 1 := by
      have htot : (∑ u : ZMod p × ZMod p, ((multSet P u).card - (p + 1))) = 0 := by
        have h1 : (∑ u : ZMod p × ZMod p, ((multSet P u).card - (p + 1))) +
            (∑ _u : ZMod p × ZMod p, (p + 1)) = ∑ u : ZMod p × ZMod p, (multSet P u).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => Nat.sub_add_cancel (hge_p1 u))
        rw [hsum_m, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
          smul_eq_mul] at h1
        have : p * p * (p + 1) = p ^ 2 * (p + 1) := by ring
        omega
      intro u
      have h0 := (Finset.sum_eq_zero_iff.mp htot) u (Finset.mem_univ u)
      have h1 := hge_p1 u
      omega
    -- Sum `(multSet P u).card` along the affine line `Λ = {u | A_{k₁}(u) = 0}` (`|Λ| = p`)!
    -- On `Λ`: LHS = `p * (p + 1)`; RHS = `p * (# lifts of M matching k₁) + p²`!
    -- Since `k₁, k₂` both match `k₁`, `# ≥ 2`, so RHS `≥ 2p + p² > p² + p`, CONTRADICTION!
    let Λ := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun u =>
      (a₁ P k₁ : ZMod p) * u.1 + (a₂ P k₁ : ZMod p) * u.2 + (b P k₁ : ZMod p) = 0)
    have hk₁_inc : k₁ ∈ incIdx P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk₁).2.symm ▸ hMP⟩
    have hΛ_card : Λ.card = p := card_affine_line_zeros (ha_nz P k₁ hk₁_inc)
    have hlhs : (∑ u ∈ Λ, (multSet P u).card) = p * (p + 1) := by
      rw [Finset.sum_congr rfl (fun u _ => heq_p1 u), Finset.sum_const, hΛ_card, smul_eq_mul]
    have hrhs_ge : p * 2 + p ^ 2 ≤ ∑ u ∈ Λ, (multSet P u).card := by
      simp_rw [multSet, Finset.card_filter]
      rw [Finset.sum_comm]
      -- Split `incIdx P` into `lineIdx M` and `incIdx P \ lineIdx M`.
      have hsub_M : lineIdx M ⊆ incIdx P := fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.symm ▸ hMP⟩
      rw [← Finset.sum_sdiff hsub_M]
      -- Each `k ∈ incIdx P \ lineIdx M` has a different slope from `k₁`, hence meets `Λ` in 1 point!
      have hother : (∑ k ∈ incIdx P \ lineIdx M,
          ∑ u ∈ Λ, if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) ≥
          p ^ 2 := by
        have hterm_ge : ∀ k ∈ incIdx P \ lineIdx M,
            1 ≤ ∑ u ∈ Λ, if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0 := by
          intro k hk
          obtain ⟨hk_inc, hk_notM⟩ := Finset.mem_sdiff.mp hk
          have hneM : projL k₁ ≠ projL k := by
            rw [(Finset.mem_filter.mp hk₁).2]
            intro h; exact hk_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
          have hdet : (a₁ P k₁ : ZMod p) * (a₂ P k : ZMod p) -
              (a₂ P k₁ : ZMod p) * (a₁ P k : ZMod p) ≠ 0 := by
            intro h0; exact hneM ((hdet_zero_iff P k₁ k hk₁_inc hk_inc).mp h0)
          obtain ⟨u, hu1, hu2⟩ := exists_affine_intersection (b₁ := (b P k₁ : ZMod p))
            (b₂ := (b P k : ZMod p)) hdet
          have huΛ : u ∈ Λ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩
          calc
            1 = (if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) :=
                  by simp [hu2]
            _ ≤ ∑ v ∈ Λ, (if (a₁ P k : ZMod p) * v.1 + (a₂ P k : ZMod p) * v.2 + (b P k : ZMod p) = 0 then 1 else 0) :=
                  Finset.single_le_sum (f := fun v => if (a₁ P k : ZMod p) * v.1 + (a₂ P k : ZMod p) * v.2 + (b P k : ZMod p) = 0 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) huΛ
        calc
          p ^ 2 = (incIdx P \ lineIdx M).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_M, hinc_eq P, hline_eq M]
            zify [show p ≤ p * (p + 1) by nlinarith]; ring
          _ = ∑ _k ∈ incIdx P \ lineIdx M, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum hterm_ge
      -- In `lineIdx M`, BOTH `k₁` and `k₂` contribute `p`!
      have hsame_ge : p * 2 ≤ ∑ k ∈ lineIdx M,
          ∑ u ∈ Λ, if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0 := by
        have hpair_sub : ({k₁, k₂} : Finset _) ⊆ lineIdx M := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hk₁
          · rw [Finset.mem_singleton.mp hx2]; exact hk₂
        have hpair_val : (∑ k ∈ ({k₁, k₂} : Finset _),
            ∑ u ∈ Λ, if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) =
            p * 2 := by
          rw [Finset.sum_pair hne]
          have hv1 : (∑ u ∈ Λ,
              if (a₁ P k₁ : ZMod p) * u.1 + (a₂ P k₁ : ZMod p) * u.2 + (b P k₁ : ZMod p) = 0 then 1 else 0) = p := by
            rw [Finset.sum_congr rfl (g := fun _ => 1)
                (fun u hu => by simp only [(Finset.mem_filter.mp hu).2, ↓reduceIte]),
              Finset.sum_const, hΛ_card, smul_eq_mul, mul_one]
          have hv2 : (∑ u ∈ Λ,
              if (a₁ P k₂ : ZMod p) * u.1 + (a₂ P k₂ : ZMod p) * u.2 + (b P k₂ : ZMod p) = 0 then 1 else 0) = p := by
            rw [Finset.sum_congr rfl (g := fun _ => 1)
                (fun u hu => by simp only [(hsame u).mp (Finset.mem_filter.mp hu).2, ↓reduceIte]),
              Finset.sum_const, hΛ_card, smul_eq_mul, mul_one]
          rw [hv1, hv2]; ring
        rw [← hpair_val]
        exact Finset.sum_le_sum_of_subset hpair_sub
      omega
    have hp_pos : 0 < p := hp.out.pos
    nlinarith
  -- (ii) If `isConc P` (concentrated), then for EVERY `M ∈ linesThrough P` and ALL `k₁, k₂ ∈ lineIdx M`,
  --      `sameLineAt P k₁ k₂`!
  --      AND moreover, for EVERY `M ∈ linesThrough P`, there exists `u₀ : (ZMod p)²` with `multSet P u₀ = lineIdx M`!
  have hconc_all_same : ∀ P, isConc P →
      (∀ M, P2.incident M P → ∀ k₁ ∈ lineIdx M, ∀ k₂ ∈ lineIdx M, sameLineAt P k₁ k₂) ∧
      (∀ M, P2.incident M P → ∃ u₀ : ZMod p × ZMod p, multSet P u₀ = lineIdx M) := by
    intro P ⟨u₀, hu₀⟩
    obtain ⟨M₀, hM₀P, hset₀⟩ := hcard_p_single_line P u₀ hu₀
    -- Pick one representative `k₀ ∈ lineIdx M₀` (`Λ₀ = {u | A_{k₀}(u) = 0}`).
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by rw [hline_eq M₀]; exact hp.out.pos)
    have hk₀_inc : k₀ ∈ incIdx P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk₀).2.symm ▸ hM₀P⟩
    -- All `k ∈ lineIdx M₀` vanish at `u₀`, hence share the same affine line `Λ₀`!
    have hM₀_same : ∀ k ∈ lineIdx M₀, sameLineAt P k k₀ := by
      intro k hk
      apply hsame_of_common P M₀ k k₀ hM₀P hk hk₀
      have hk_m : k ∈ multSet P u₀ := by rw [hset₀]; exact hk
      have hk₀_m : k₀ ∈ multSet P u₀ := by rw [hset₀]; exact hk₀
      exact ⟨u₀, (Finset.mem_filter.mp hk_m).2, (Finset.mem_filter.mp hk₀_m).2⟩
    let Λ₀ := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun u =>
      (a₁ P k₀ : ZMod p) * u.1 + (a₂ P k₀ : ZMod p) * u.2 + (b P k₀ : ZMod p) = 0)
    have hΛ₀_card : Λ₀.card = p := card_affine_line_zeros (ha_nz P k₀ hk₀_inc)
    -- Every `u ∉ Λ₀` has NO factor from `lineIdx M₀`, and the sum of `(multSet P u).card` over `u ∉ Λ₀`
    -- equals `p * (p² - p) = p * |univ \ Λ₀|`, so EVERY `u ∉ Λ₀` has `(multSet P u).card = p`!
    have hout_eq_p : ∀ u : ZMod p × ZMod p, u ∉ Λ₀ → (multSet P u).card = p := by
      let Out := (Finset.univ : Finset (ZMod p × ZMod p)) \ Λ₀
      have hOut_card : Out.card = p ^ 2 - p := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Λ₀), Finset.card_univ,
          Fintype.card_prod, ZMod.card, hΛ₀_card, sq]
      have hsum_out : (∑ u ∈ Out, (multSet P u).card) = p * Out.card := by
        simp_rw [multSet, Finset.card_filter]
        rw [Finset.sum_comm]
        have hsub_M₀ : lineIdx M₀ ⊆ incIdx P := fun k hk =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.symm ▸ hM₀P⟩
        rw [← Finset.sum_sdiff hsub_M₀]
        have hM₀_zero : (∑ k ∈ lineIdx M₀, ∑ u ∈ Out,
            if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun u hu => ?_))
          have hu_not : u ∉ Λ₀ := (Finset.mem_sdiff.mp hu).2
          have hne0 : (a₁ P k₀ : ZMod p) * u.1 + (a₂ P k₀ : ZMod p) * u.2 + (b P k₀ : ZMod p) ≠ 0 := by
            intro h0; exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          have hnek : (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) ≠ 0 :=
            fun h0 => hne0 ((hM₀_same k hk u).mp h0)
          simp [hnek]
        -- For every `k ∈ incIdx P \ lineIdx M₀`, its affine line meets `Λ₀` in 1 point, hence meets `Out` in `p - 1` points!
        have hother_eq : ∀ k ∈ incIdx P \ lineIdx M₀,
            (∑ u ∈ Out,
              if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) =
              p - 1 := by
          intro k hk
          obtain ⟨hk_inc, hk_notM⟩ := Finset.mem_sdiff.mp hk
          have htot_k : (∑ u : ZMod p × ZMod p,
              if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) = p := by
            rw [← Finset.card_filter]; exact card_affine_line_zeros (ha_nz P k hk_inc)
          have hΛ_k : (∑ u ∈ Λ₀,
              if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0) = 1 := by
            have hneM : projL k₀ ≠ projL k := by
              rw [(Finset.mem_filter.mp hk₀).2]
              intro h; exact hk_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
            have hdet : (a₁ P k₀ : ZMod p) * (a₂ P k : ZMod p) -
                (a₂ P k₀ : ZMod p) * (a₁ P k : ZMod p) ≠ 0 := by
              intro h0; exact hneM ((hdet_zero_iff P k₀ k hk₀_inc hk_inc).mp h0)
            obtain ⟨u₁, hu1, hu2⟩ := exists_affine_intersection (b₁ := (b P k₀ : ZMod p))
              (b₂ := (b P k : ZMod p)) hdet
            rw [Finset.sum_eq_single u₁]
            · simp [hu2]
            · intro u hu hne
              have hne2 : (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) ≠ 0 := by
                intro h2; apply hne
                have h1 := (Finset.mem_filter.mp hu).2
                have hd1 : (a₁ P k₀ : ZMod p) * (u.1 - u₁.1) + (a₂ P k₀ : ZMod p) * (u.2 - u₁.2) = 0 := by
                  linear_combination h1 - hu1
                have hd2 : (a₁ P k : ZMod p) * (u.1 - u₁.1) + (a₂ P k : ZMod p) * (u.2 - u₁.2) = 0 := by
                  linear_combination h2 - hu2
                have hx : ((a₁ P k₀ : ZMod p) * (a₂ P k : ZMod p) - (a₂ P k₀ : ZMod p) * (a₁ P k : ZMod p)) *
                    (u.1 - u₁.1) = 0 := by linear_combination (a₂ P k : ZMod p) * hd1 - (a₂ P k₀ : ZMod p) * hd2
                have hy : ((a₁ P k₀ : ZMod p) * (a₂ P k : ZMod p) - (a₂ P k₀ : ZMod p) * (a₁ P k : ZMod p)) *
                    (u.2 - u₁.2) = 0 := by linear_combination (a₁ P k₀ : ZMod p) * hd2 - (a₁ P k : ZMod p) * hd1
                exact Prod.ext
                  (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet))
                  (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet))
              simp [hne2]
            · intro hnot
              have hmem : u₁ ∈ Λ₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩
              exact absurd hmem hnot
          have hsplit := Finset.sum_sdiff (Finset.subset_univ Λ₀)
            (f := fun u => if (a₁ P k : ZMod p) * u.1 + (a₂ P k : ZMod p) * u.2 + (b P k : ZMod p) = 0 then 1 else 0)
          change (∑ u ∈ Out, _) + (∑ u ∈ Λ₀, _) = ∑ u : ZMod p × ZMod p, _ at hsplit
          omega
        rw [hM₀_zero, add_zero, Finset.sum_congr rfl hother_eq, Finset.sum_const,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_M₀, hinc_eq P, hline_eq M₀,
          smul_eq_mul, hOut_card]
        have h1 : p * (p + 1) - p = p ^ 2 := by zify [show p ≤ p * (p + 1) by nlinarith]; ring
        rw [h1]
        have h2 : p ^ 2 * (p - 1) = p * (p ^ 2 - p) := by
          zify [show 1 ≤ p by omega, show p ≤ p ^ 2 by nlinarith]; ring
        exact h2
      have htot : (∑ u ∈ Out, ((multSet P u).card - p)) = 0 := by
        have h1 : (∑ u ∈ Out, ((multSet P u).card - p)) + (∑ _u ∈ Out, p) =
            ∑ u ∈ Out, (multSet P u).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => Nat.sub_add_cancel (hmult_ge P u))
        rw [hsum_out, Finset.sum_const, smul_eq_mul] at h1
        rw [mul_comm Out.card p] at h1
        omega
      intro u hu
      have huOut : u ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      have h0 := (Finset.sum_eq_zero_iff.mp htot) u huOut
      have hge := hmult_ge P u
      omega
    -- Now for ANY `M ∈ linesThrough P`!
    -- If `M = M₀`, we already have `multSet P u₀ = lineIdx M₀` and `sameLineAt` for all `k₁, k₂ ∈ lineIdx M₀`!
    -- If `M ≠ M₀`, pick `k₁ ∈ lineIdx M`: its affine line has `p` points, only `1` on `Λ₀`,
    -- so `p - 1 ≥ 1` points `u₁ ∉ Λ₀`! At `u₁`, `(multSet P u₁).card = p`, so `multSet P u₁ = lineIdx M`!
    have hM_exists : ∀ M, P2.incident M P → ∃ u₁ : ZMod p × ZMod p, multSet P u₁ = lineIdx M := by
      intro M hMP
      by_cases hMM : M = M₀
      · subst hMM; exact ⟨u₀, hset₀⟩
      · obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by rw [hline_eq M]; exact hp.out.pos)
        have hk₁_inc : k₁ ∈ incIdx P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk₁).2.symm ▸ hMP⟩
        -- The affine line of `k₁` meets `Λ₀` in 1 point, so has `p - 1 ≥ 1` points outside `Λ₀`!
        let Λ₁ := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun u =>
          (a₁ P k₁ : ZMod p) * u.1 + (a₂ P k₁ : ZMod p) * u.2 + (b P k₁ : ZMod p) = 0)
        have hΛ₁_card : Λ₁.card = p := card_affine_line_zeros (ha_nz P k₁ hk₁_inc)
        have hneM : projL k₀ ≠ projL k₁ := by
          rw [(Finset.mem_filter.mp hk₀).2, (Finset.mem_filter.mp hk₁).2]; exact Ne.symm hMM
        have hdet : (a₁ P k₀ : ZMod p) * (a₂ P k₁ : ZMod p) -
            (a₂ P k₀ : ZMod p) * (a₁ P k₁ : ZMod p) ≠ 0 := by
          intro h0; exact hneM ((hdet_zero_iff P k₀ k₁ hk₀_inc hk₁_inc).mp h0)
        have hnot_sub : ¬ Λ₁ ⊆ Λ₀ := by
          intro hsub
          have heq : Λ₁ = Λ₀ := Finset.eq_of_subset_of_card_le hsub (by rw [hΛ₁_card, hΛ₀_card])
          -- Two distinct points of `Λ₁` are also in `Λ₀`, impossible since `hdet ≠ 0`!
          have hgt1 : 1 < Λ₁.card := by rw [hΛ₁_card]; exact hp.out.one_lt
          obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hgt1
          have h1a := (Finset.mem_filter.mp hu₁).2
          have h2a := (Finset.mem_filter.mp hu₂).2
          have h1b := (Finset.mem_filter.mp (heq ▸ hu₁)).2
          have h2b := (Finset.mem_filter.mp (heq ▸ hu₂)).2
          have hd1 : (a₁ P k₀ : ZMod p) * (u₁.1 - u₂.1) + (a₂ P k₀ : ZMod p) * (u₁.2 - u₂.2) = 0 := by
            linear_combination h1b - h2b
          have hd2 : (a₁ P k₁ : ZMod p) * (u₁.1 - u₂.1) + (a₂ P k₁ : ZMod p) * (u₁.2 - u₂.2) = 0 := by
            linear_combination h1a - h2a
          have hx : ((a₁ P k₀ : ZMod p) * (a₂ P k₁ : ZMod p) - (a₂ P k₀ : ZMod p) * (a₁ P k₁ : ZMod p)) *
              (u₁.1 - u₂.1) = 0 := by linear_combination (a₂ P k₁ : ZMod p) * hd1 - (a₂ P k₀ : ZMod p) * hd2
          have hy : ((a₁ P k₀ : ZMod p) * (a₂ P k₁ : ZMod p) - (a₂ P k₀ : ZMod p) * (a₁ P k₁ : ZMod p)) *
              (u₁.2 - u₂.2) = 0 := by linear_combination (a₁ P k₀ : ZMod p) * hd2 - (a₁ P k₁ : ZMod p) * hd1
          exact hne (Prod.ext
            (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet))
            (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)))
        obtain ⟨u₁, hu₁Λ₁, hu₁_notΛ₀⟩ := Finset.not_subset.mp hnot_sub
        have hcard_u₁ : (multSet P u₁).card = p := hout_eq_p u₁ hu₁_notΛ₀
        obtain ⟨M₁, _, hset₁⟩ := hcard_p_single_line P u₁ hcard_u₁
        have hk₁_in : k₁ ∈ multSet P u₁ :=
          Finset.mem_filter.mpr ⟨hk₁_inc, (Finset.mem_filter.mp hu₁Λ₁).2⟩
        have hM₁_eq : M₁ = M := by
          have hk₁_M₁ : k₁ ∈ lineIdx M₁ := hset₁ ▸ hk₁_in
          rw [← (Finset.mem_filter.mp hk₁_M₁).2, (Finset.mem_filter.mp hk₁).2]
        rw [hM₁_eq] at hset₁
        exact ⟨u₁, hset₁⟩
    refine ⟨?_, hM_exists⟩
    intro M hMP k₁ hk₁ k₂ hk₂
    obtain ⟨u₁, hu₁⟩ := hM_exists M hMP
    have hk₁_m : k₁ ∈ multSet P u₁ := by rw [hu₁]; exact hk₁
    have hk₂_m : k₂ ∈ multSet P u₁ := by rw [hu₁]; exact hk₂
    exact hsame_of_common P M k₁ k₂ hMP hk₁ hk₂
      ⟨u₁, (Finset.mem_filter.mp hk₁_m).2, (Finset.mem_filter.mp hk₂_m).2⟩
  -- STEP 4: Compare two distinct lifts `k₁ ≠ k₂` of ANY line `M` to prove that for EVERY line `M`,
  -- the set of concentrated points on `M` has cardinality `1` or `p + 1`!
  -- First, characterize `sameLineAt P k₁ k₂` via `dot3 v P.vec = 0` where `a • L k₂ - L k₁ = p • v`!
  have hsame_iff_v : ∀ M k₁ k₂, k₁ ∈ lineIdx M → k₂ ∈ lineIdx M →
      ∃ v : Fin 3 → ZMod p, ∀ P ∈ P2.ptsOn M,
        (sameLineAt P k₁ k₂ ↔ dot3 v P.vec = 0) := by
    intro M k₁ k₂ hk₁ hk₂
    have hM1 : projL k₁ = M := (Finset.mem_filter.mp hk₁).2
    have hM2 : projL k₂ = M := (Finset.mem_filter.mp hk₂).2
    let c₁ := P2.leadScalar (Lmod k₁)
    let c₂ := P2.leadScalar (Lmod k₂)
    have hc1 : c₁ ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₁)
    have hc2 : c₂ ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₂)
    -- Lift `α := c₁ * c₂⁻¹` to an integer `A` so `A • L k₂ ≡ L k₁ (mod p)`.
    let α : ZMod p := c₁ * c₂⁻¹
    have hα_ne : α ≠ 0 := mul_ne_zero hc1 (inv_ne_zero hc2)
    let A : ℤ := (α.val : ℤ)
    have hA_mod : (A : ZMod p) = α := by simp [A]
    have hmod_eq : ∀ i : Fin 3, (p : ℤ) ∣ A * L k₂ i - L k₁ i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_mul, hA_mod]
      change α * Lmod k₂ i - Lmod k₁ i = 0
      have h1 := congrFun (P2.leadScalar_smul_ofVec (hLmod_ne k₁)) i
      have h2 := congrFun (P2.leadScalar_smul_ofVec (hLmod_ne k₂)) i
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [show P2.ofVec (Lmod k₁) = M from hM1] at h1
      rw [show P2.ofVec (Lmod k₂) = M from hM2] at h2
      change c₁ * M.vec i = Lmod k₁ i at h1
      change c₂ * M.vec i = Lmod k₂ i at h2
      rw [← h1, ← h2]
      calc
        c₁ * c₂⁻¹ * (c₂ * M.vec i) - c₁ * M.vec i
            = c₁ * (c₂⁻¹ * c₂) * M.vec i - c₁ * M.vec i := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hc2]; ring
    let vint : Fin 3 → ℤ := fun i => (A * L k₂ i - L k₁ i) / p
    have hvint : ∀ i, (p : ℤ) * vint i = A * L k₂ i - L k₁ i :=
      fun i => Int.mul_ediv_cancel' (hmod_eq i)
    refine ⟨fun i => (vint i : ZMod p), fun P hP => ?_⟩
    have hMP : P2.incident M P := (Finset.mem_filter.mp hP).2
    have hk₁_inc : k₁ ∈ incIdx P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM1.symm ▸ hMP⟩
    have hk₂_inc : k₂ ∈ incIdx P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM2.symm ▸ hMP⟩
    -- Notice `A * b P k₂ - b P k₁ = dot3 vint P.intVec`!
    have hb_diff : A * b P k₂ - b P k₁ = dot3 vint P.intVec := by
      apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
      have hb1 : (p : ℤ) * b P k₁ = dot3 (L k₁) P.intVec :=
        Int.mul_ediv_cancel' ((hinc_iff_dvd P k₁).mp hk₁_inc)
      have hb2 : (p : ℤ) * b P k₂ = dot3 (L k₂) P.intVec :=
        Int.mul_ediv_cancel' ((hinc_iff_dvd P k₂).mp hk₂_inc)
      have hdot_v : (p : ℤ) * dot3 vint P.intVec =
          A * dot3 (L k₂) P.intVec - dot3 (L k₁) P.intVec := by
        simp only [dot3]
        have h0 := hvint 0; have h1 := hvint 1; have h2 := hvint 2
        linear_combination h0 * P.intVec 0 + h1 * P.intVec 1 + h2 * P.intVec 2
      linear_combination A * hb2 - hb1 - hdot_v
    have hdot_v_mod : ((dot3 vint P.intVec : ℤ) : ZMod p) =
        dot3 (fun i => (vint i : ZMod p)) P.vec := by
      have h := (dot3_map (Int.castRingHom (ZMod p)) vint P.intVec).symm
      simpa only [Int.coe_castRingHom, P2.intVec_cast] using h
    -- Also `α * a₁ P k₂ = a₁ P k₁` and `α * a₂ P k₂ = a₂ P k₁` in `ZMod p`!
    have ha1_eq : α * (a₁ P k₂ : ZMod p) = (a₁ P k₁ : ZMod p) := by
      have h1 := (Prod.mk.inj (ha_eq_slope P k₁)).1
      have h2 := (Prod.mk.inj (ha_eq_slope P k₂)).1
      rw [h1, h2, hM1, hM2]
      calc
        c₁ * c₂⁻¹ * (c₂ * (P2.localSlope P M).1)
            = c₁ * (c₂⁻¹ * c₂) * (P2.localSlope P M).1 := by ring
        _ = c₁ * (P2.localSlope P M).1 := by rw [inv_mul_cancel₀ hc2, mul_one]
    have ha2_eq : α * (a₂ P k₂ : ZMod p) = (a₂ P k₁ : ZMod p) := by
      have h1 := (Prod.mk.inj (ha_eq_slope P k₁)).2
      have h2 := (Prod.mk.inj (ha_eq_slope P k₂)).2
      rw [h1, h2, hM1, hM2]
      calc
        c₁ * c₂⁻¹ * (c₂ * (P2.localSlope P M).2)
            = c₁ * (c₂⁻¹ * c₂) * (P2.localSlope P M).2 := by ring
        _ = c₁ * (P2.localSlope P M).2 := by rw [inv_mul_cancel₀ hc2, mul_one]
    have hdiff_mod : α * (b P k₂ : ZMod p) - (b P k₁ : ZMod p) =
        dot3 (fun i => (vint i : ZMod p)) P.vec := by
      rw [← hdot_v_mod, ← hb_diff]
      push_cast; rw [hA_mod]
    constructor
    · intro hsame
      -- Pick a point `u` on `A_{k₁}(u) = 0`; then `A_{k₂}(u) = 0` as well!
      have hcard := card_affine_line_zeros (b := (b P k₁ : ZMod p)) (ha_nz P k₁ hk₁_inc)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hcard]; exact hp.out.pos)
      have hu1 := (Finset.mem_filter.mp hu).2
      have hu2 := (hsame u).mp hu1
      rw [← hdiff_mod]
      linear_combination α * hu2 - hu1 - u.1 * ha1_eq - u.2 * ha2_eq
    · intro hv0 u
      have hb_eq : α * (b P k₂ : ZMod p) = (b P k₁ : ZMod p) :=
        sub_eq_zero.mp (hdiff_mod.trans hv0)
      have hrel : (a₁ P k₁ : ZMod p) * u.1 + (a₂ P k₁ : ZMod p) * u.2 + (b P k₁ : ZMod p) =
          α * ((a₁ P k₂ : ZMod p) * u.1 + (a₂ P k₂ : ZMod p) * u.2 + (b P k₂ : ZMod p)) := by
        rw [← ha1_eq, ← ha2_eq, ← hb_eq]; ring
      rw [hrel, mul_eq_zero, or_iff_right hα_ne]
  -- Now prove: for EVERY line `M`, `ptsOn M` meets `{P | isConc P}` in `1` or `p + 1` points!
  have hline_meets_conc : ∀ M : P2 p,
      (∃ P₀ ∈ P2.ptsOn M, ∀ P ∈ P2.ptsOn M, isConc P ↔ P = P₀) ∨
      (∀ P ∈ P2.ptsOn M, isConc P) := by
    intro M
    have hgt1 : 1 < (lineIdx M).card := by rw [hline_eq M]; exact hp.out.one_lt
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨v, hv⟩ := hsame_iff_v M k₁ k₂ hk₁ hk₂
    -- At every `P ∈ ptsOn M`, `isConc P ↔ sameLineAt P k₁ k₂ ↔ dot3 v P.vec = 0`!
    have hiff : ∀ P ∈ P2.ptsOn M, isConc P ↔ dot3 v P.vec = 0 := by
      intro P hP
      have hMP := (Finset.mem_filter.mp hP).2
      rw [← hv P hP]
      constructor
      · intro hc; exact (hconc_all_same P hc).1 M hMP k₁ hk₁ k₂ hk₂
      · intro hs; by_contra hnc; exact huniform_distinct P hnc M hMP k₁ hk₁ k₂ hk₂ hne hs
    by_cases hv0 : v = 0
    · right
      intro P hP
      rw [hiff P hP, hv0]; simp [dot3]
    · let N := P2.ofVec v
      have hdot_iff : ∀ P : P2 p, dot3 v P.vec = 0 ↔ P2.incident N P := by
        intro P
        unfold P2.incident
        rw [← P2.leadScalar_smul_ofVec hv0, dot3_smul_left, mul_eq_zero,
          or_iff_right (P2.leadScalar_ne_zero hv0)]
      by_cases hNM : N = M
      · right
        intro P hP
        rw [hiff P hP, hdot_iff P, hNM]
        exact (Finset.mem_filter.mp hP).2
      · left
        obtain ⟨P₀, ⟨h1, h2⟩, huniq⟩ := P2.exists_unique_intersection hNM
        refine ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, fun P hP => ?_⟩
        rw [hiff P hP, hdot_iff P]
        constructor
        · intro hNP; exact huniq P ⟨hNP, (Finset.mem_filter.mp hP).2⟩
        · intro hEq; rw [hEq]; exact h1
  -- Combinatorial deduction on `PG(2, p)`: there EXISTS a line `M₀` with `∀ P ∈ ptsOn M₀, isConc P`!
  have hexists_full_line : ∃ M₀ : P2 p, ∀ P ∈ P2.ptsOn M₀, isConc P := by
    -- Pick any line `M₁` (e.g., `P2.inf₂`); `M₁` contains at least one `P₁` with `isConc P₁`.
    have hP1 : ∃ P₁ : P2 p, isConc P₁ := by
      rcases hline_meets_conc P2.inf₂ with ⟨P₀, hP₀M, hP₀⟩ | hall_M
      · exact ⟨P₀, (hP₀ P₀ hP₀M).mpr rfl⟩
      · obtain ⟨P₀, hP₀⟩ := Finset.card_pos.mp (by rw [P2.card_ptsOn (P2.inf₂ (p := p))]; omega)
        exact ⟨P₀, hall_M P₀ hP₀⟩
    obtain ⟨P₁, hconc1⟩ := hP1
    -- Pick a line `M₂` NOT passing through `P₁` (`linesNotThrough P₁` has card `p² > 0`).
    obtain ⟨M₂, hM₂⟩ := Finset.card_pos.mp (by rw [P2.card_linesNotThrough P₁]; positivity)
    have hM₂_not : ¬ P2.incident M₂ P₁ := (Finset.mem_filter.mp hM₂).2
    -- `M₂` contains at least one `P₂` with `isConc P₂`, and `P₂ ≠ P₁` since `M₂` misses `P₁`!
    have hP2 : ∃ P₂ ∈ P2.ptsOn M₂, isConc P₂ := by
      rcases hline_meets_conc M₂ with ⟨P₀, hP₀M, hP₀⟩ | hall_M
      · exact ⟨P₀, hP₀M, (hP₀ P₀ hP₀M).mpr rfl⟩
      · obtain ⟨P₀, hP₀⟩ := Finset.card_pos.mp (by rw [P2.card_ptsOn M₂]; omega)
        exact ⟨P₀, hP₀, hall_M P₀ hP₀⟩
    obtain ⟨P₂, hP₂M, hconc2⟩ := hP2
    have hP12 : P₁ ≠ P₂ := by
      intro heq; rw [← heq] at hP₂M; exact hM₂_not (Finset.mem_filter.mp hP₂M).2
    -- Let `M₀` be the unique line joining `P₁` and `P₂`! Both `P₁, P₂ ∈ ptsOn M₀` are concentrated!
    obtain ⟨M₀, ⟨h1, h2⟩, _⟩ := P2.exists_unique_joining_line hP12
    rcases hline_meets_conc M₀ with ⟨P₀, _, huniq⟩ | hall_M₀
    · exfalso
      have e1 : P₁ = P₀ := (huniq P₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)).mp hconc1
      have e2 : P₂ = P₀ := (huniq P₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)).mp hconc2
      exact hP12 (e1.trans e2.symm)
    · exact ⟨M₀, hall_M₀⟩
  -- STEP 5: Final level-3 contradiction on the full concentrated line `M₀`!
  obtain ⟨M₀, hM₀_conc⟩ := hexists_full_line
  -- Pick two distinct lifts `k₁ ≠ k₂` of `M₀`!
  have hgt1 : 1 < (lineIdx M₀).card := by rw [hline_eq M₀]; exact hp.out.one_lt
  obtain ⟨k₁, hk₁, k₂, hk₂, hk12_ne⟩ := Finset.one_lt_card.mp hgt1
  -- Normalize `k₂` by a coprime unit `U : ℤ` (`¬ p ∣ U`) so `U • L k₂ ≡ L k₁ (mod p²)`!
  have hnorm_mod_sq : ∃ (U : ℤ) (w : Fin 3 → ℤ),
      ¬ (p : ℤ) ∣ U ∧ ∀ i, U * L k₂ i = L k₁ i + (p : ℤ) ^ 2 * w i := by
    have hM1 : projL k₁ = M₀ := (Finset.mem_filter.mp hk₁).2
    have hM2 : projL k₂ = M₀ := (Finset.mem_filter.mp hk₂).2
    let c₁ := P2.leadScalar (Lmod k₁)
    let c₂ := P2.leadScalar (Lmod k₂)
    have hc1 : c₁ ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₁)
    have hc2 : c₂ ≠ 0 := P2.leadScalar_ne_zero (hLmod_ne k₂)
    let α : ZMod p := c₁ * c₂⁻¹
    have hα_ne : α ≠ 0 := mul_ne_zero hc1 (inv_ne_zero hc2)
    let A : ℤ := (α.val : ℤ)
    have hA_mod : (A : ZMod p) = α := by simp [A]
    have hmod_eq : ∀ i : Fin 3, (p : ℤ) ∣ A * L k₂ i - L k₁ i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_mul, hA_mod]
      change α * Lmod k₂ i - Lmod k₁ i = 0
      have h1 := congrFun (P2.leadScalar_smul_ofVec (hLmod_ne k₁)) i
      have h2 := congrFun (P2.leadScalar_smul_ofVec (hLmod_ne k₂)) i
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [show P2.ofVec (Lmod k₁) = M₀ from hM1] at h1
      rw [show P2.ofVec (Lmod k₂) = M₀ from hM2] at h2
      change c₁ * M₀.vec i = Lmod k₁ i at h1
      change c₂ * M₀.vec i = Lmod k₂ i at h2
      rw [← h1, ← h2]
      calc
        c₁ * c₂⁻¹ * (c₂ * M₀.vec i) - c₁ * M₀.vec i
            = c₁ * (c₂⁻¹ * c₂) * M₀.vec i - c₁ * M₀.vec i := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hc2]; ring
    let vint : Fin 3 → ℤ := fun i => (A * L k₂ i - L k₁ i) / p
    have hvint : ∀ i, (p : ℤ) * vint i = A * L k₂ i - L k₁ i :=
      fun i => Int.mul_ediv_cancel' (hmod_eq i)
    let vbar : Fin 3 → ZMod p := fun i => (vint i : ZMod p)
    -- For EVERY `P ∈ ptsOn M₀`, `dot3 vbar P.vec = 0` (since `sameLineAt P k₁ k₂`!).
    have hvbar_orth : ∀ P ∈ P2.ptsOn M₀, dot3 vbar P.vec = 0 := by
      intro P hP
      have hMP := (Finset.mem_filter.mp hP).2
      have hk₁_inc : k₁ ∈ incIdx P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM1.symm ▸ hMP⟩
      have hk₂_inc : k₂ ∈ incIdx P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM2.symm ▸ hMP⟩
      have hsame := (hconc_all_same P (hM₀_conc P hP)).1 M₀ hMP k₁ hk₁ k₂ hk₂
      -- Same computation as `hsame_iff_v`!
      have hb_diff : A * b P k₂ - b P k₁ = dot3 vint P.intVec := by
        apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
        have hb1 : (p : ℤ) * b P k₁ = dot3 (L k₁) P.intVec :=
          Int.mul_ediv_cancel' ((hinc_iff_dvd P k₁).mp hk₁_inc)
        have hb2 : (p : ℤ) * b P k₂ = dot3 (L k₂) P.intVec :=
          Int.mul_ediv_cancel' ((hinc_iff_dvd P k₂).mp hk₂_inc)
        have hdot_v : (p : ℤ) * dot3 vint P.intVec =
            A * dot3 (L k₂) P.intVec - dot3 (L k₁) P.intVec := by
          simp only [dot3]
          have h0 := hvint 0; have h1 := hvint 1; have h2 := hvint 2
          linear_combination h0 * P.intVec 0 + h1 * P.intVec 1 + h2 * P.intVec 2
        linear_combination A * hb2 - hb1 - hdot_v
      have hdot_v_mod : ((dot3 vint P.intVec : ℤ) : ZMod p) = dot3 vbar P.vec := by
        have h := (dot3_map (Int.castRingHom (ZMod p)) vint P.intVec).symm
        simpa only [Int.coe_castRingHom, P2.intVec_cast, vbar] using h
      have ha1_eq : α * (a₁ P k₂ : ZMod p) = (a₁ P k₁ : ZMod p) := by
        have h1 := (Prod.mk.inj (ha_eq_slope P k₁)).1
        have h2 := (Prod.mk.inj (ha_eq_slope P k₂)).1
        rw [h1, h2, hM1, hM2]
        calc
          c₁ * c₂⁻¹ * (c₂ * (P2.localSlope P M₀).1)
              = c₁ * (c₂⁻¹ * c₂) * (P2.localSlope P M₀).1 := by ring
          _ = c₁ * (P2.localSlope P M₀).1 := by rw [inv_mul_cancel₀ hc2, mul_one]
      have ha2_eq : α * (a₂ P k₂ : ZMod p) = (a₂ P k₁ : ZMod p) := by
        have h1 := (Prod.mk.inj (ha_eq_slope P k₁)).2
        have h2 := (Prod.mk.inj (ha_eq_slope P k₂)).2
        rw [h1, h2, hM1, hM2]
        calc
          c₁ * c₂⁻¹ * (c₂ * (P2.localSlope P M₀).2)
              = c₁ * (c₂⁻¹ * c₂) * (P2.localSlope P M₀).2 := by ring
          _ = c₁ * (P2.localSlope P M₀).2 := by rw [inv_mul_cancel₀ hc2, mul_one]
      have hcard := card_affine_line_zeros (b := (b P k₁ : ZMod p)) (ha_nz P k₁ hk₁_inc)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hcard]; exact hp.out.pos)
      have hu1 := (Finset.mem_filter.mp hu).2
      have hu2 := (hsame u).mp hu1
      rw [← hdot_v_mod, ← hb_diff]
      push_cast; rw [hA_mod]
      linear_combination α * hu2 - hu1 - u.1 * ha1_eq - u.2 * ha2_eq
    -- Since `vbar` is orthogonal to ALL `p + 1 ≥ 3` points of `M₀`, `vbar = μ • Lmod k₁` for some `μ`!
    have hvbar_prop : ∃ μ : ZMod p, vbar = μ • Lmod k₁ := by
      by_cases hv0 : vbar = 0
      · exact ⟨0, by simp [hv0]⟩
      · have hN_eq : P2.ofVec vbar = M₀ := by
          have hgt1_M : 1 < (P2.ptsOn M₀).card := by rw [P2.card_ptsOn]; omega
          obtain ⟨P₁, hP₁, P₂, hP₂, hP12⟩ := Finset.one_lt_card.mp hgt1_M
          obtain ⟨L_join, _, huniq⟩ := P2.exists_unique_joining_line hP12
          have hinc_N : ∀ P ∈ P2.ptsOn M₀, P2.incident (P2.ofVec vbar) P := by
            intro P hP
            unfold P2.incident
            have h0 := hvbar_orth P hP
            rw [← P2.leadScalar_smul_ofVec hv0, dot3_smul_left] at h0
            exact (mul_eq_zero.mp h0).resolve_left (P2.leadScalar_ne_zero hv0)
          have h1 := huniq (P2.ofVec vbar) ⟨hinc_N P₁ hP₁, hinc_N P₂ hP₂⟩
          have h2 := huniq M₀ ⟨(Finset.mem_filter.mp hP₁).2, (Finset.mem_filter.mp hP₂).2⟩
          exact h1.trans h2.symm
        refine ⟨P2.leadScalar vbar * c₁⁻¹, ?_⟩
        funext i
        have h1 := congrFun (P2.leadScalar_smul_ofVec hv0) i
        have h2 := congrFun (P2.leadScalar_smul_ofVec (hLmod_ne k₁)) i
        simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [hN_eq] at h1
        rw [show P2.ofVec (Lmod k₁) = M₀ from hM1] at h2
        change c₁ * M₀.vec i = Lmod k₁ i at h2
        rw [← h1, ← h2]
        calc
          P2.leadScalar vbar * M₀.vec i
              = P2.leadScalar vbar * (c₁⁻¹ * c₁) * M₀.vec i := by rw [inv_mul_cancel₀ hc1, mul_one]
          _ = P2.leadScalar vbar * c₁⁻¹ * (c₁ * M₀.vec i) := by ring
    obtain ⟨μ, hμ⟩ := hvbar_prop
    let M_int : ℤ := (μ.val : ℤ)
    -- Take `U := A * (1 - p * M_int)`!
    let U : ℤ := A * (1 - p * M_int)
    have hU_ndvd : ¬ (p : ℤ) ∣ U := by
      rw [← intCast_zmod_ne_zero_iff]
      simp only [U, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, sub_zero, mul_one, hA_mod]
      exact hα_ne
    have hsq_dvd : ∀ i : Fin 3, (p : ℤ) ^ 2 ∣ U * L k₂ i - L k₁ i := by
      intro i
      have hsub_dvd : (p : ℤ) ∣ vint i - M_int * L k₁ i := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_mul, M_int, Int.cast_natCast, ZMod.natCast_zmod_val]
        have hi := congrFun hμ i
        simp only [Pi.smul_apply, smul_eq_mul, vbar] at hi
        exact sub_eq_zero.mpr hi
      obtain ⟨q, hq⟩ := hsub_dvd
      refine ⟨q - M_int * vint i, ?_⟩
      have hi := hvint i
      simp only [U]
      linear_combination -(1 - p * M_int) * hi + p * hq
    refine ⟨U, fun i => (U * L k₂ i - L k₁ i) / (p : ℤ) ^ 2, hU_ndvd, fun i => ?_⟩
    have hc := Int.mul_ediv_cancel' (hsq_dvd i)
    linear_combination -hc
  obtain ⟨U, w, hU_ndvd, hUw⟩ := hnorm_mod_sq
  -- Pick a point `P* ∈ ptsOn M₀` where `p ∣ dot3 w P*.intVec`!
  have hexists_Pstar : ∃ Pstar ∈ P2.ptsOn M₀, (p : ℤ) ∣ dot3 w Pstar.intVec := by
    let wbar : Fin 3 → ZMod p := fun i => (w i : ZMod p)
    have hdot_iff : ∀ P : P2 p, (p : ℤ) ∣ dot3 w P.intVec ↔ dot3 wbar P.vec = 0 := by
      intro P
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h := (dot3_map (Int.castRingHom (ZMod p)) w P.intVec).symm
      simp only [Int.coe_castRingHom, P2.intVec_cast] at h
      rw [h]
    by_cases hw0 : wbar = 0
    · obtain ⟨Pstar, hPstar⟩ := Finset.card_pos.mp (by rw [P2.card_ptsOn M₀]; omega)
      exact ⟨Pstar, hPstar, (hdot_iff Pstar).mpr (by simp [hw0, dot3])⟩
    · let N := P2.ofVec wbar
      by_cases hNM : N = M₀
      · obtain ⟨Pstar, hPstar⟩ := Finset.card_pos.mp (by rw [P2.card_ptsOn M₀]; omega)
        refine ⟨Pstar, hPstar, (hdot_iff Pstar).mpr ?_⟩
        rw [← P2.leadScalar_smul_ofVec hw0, dot3_smul_left]
        change P2.leadScalar wbar * dot3 N.vec Pstar.vec = 0
        rw [hNM]
        have hinc : dot3 M₀.vec Pstar.vec = 0 := (Finset.mem_filter.mp hPstar).2
        rw [hinc, mul_zero]
      · obtain ⟨Pstar, ⟨h1, h2⟩, _⟩ := P2.exists_unique_intersection hNM
        refine ⟨Pstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, (hdot_iff Pstar).mpr ?_⟩
        rw [← P2.leadScalar_smul_ofVec hw0, dot3_smul_left]
        change P2.leadScalar wbar * dot3 N.vec Pstar.vec = 0
        rw [h1, mul_zero]
  obtain ⟨Pstar, hPstar_M₀, hw_dvd_Pstar⟩ := hexists_Pstar
  have hM₀_Pstar : P2.incident M₀ Pstar := (Finset.mem_filter.mp hPstar_M₀).2
  -- Since `Pstar ∈ ptsOn M₀` is concentrated, by Step 3C(ii) there exists `u₀ : (ZMod p)²` with
  -- `multSet Pstar u₀ = lineIdx M₀`!
  obtain ⟨u₀, hu₀_eq⟩ := (hconc_all_same Pstar (hM₀_conc Pstar hPstar_M₀)).2 M₀ hM₀_Pstar
  let U₁ : ℤ := (u₀.1.val : ℤ)
  let U₂ : ℤ := (u₀.2.val : ℤ)
  have hdvd0 : ∀ k ∈ lineIdx M₀, (p : ℤ) ∣ a₁ Pstar k * U₁ + a₂ Pstar k * U₂ + b Pstar k := by
    intro k hk
    have hk_m : k ∈ multSet Pstar u₀ := by rw [hu₀_eq]; exact hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [U₁, U₂] using (Finset.mem_filter.mp hk_m).2
  -- By the exact same level-2 covering argument from `hcard_p_single_line`, EVERY `z : (ZMod p)²`
  -- must vanish on some `k ∈ lineIdx M₀` at level 3 (`B_k(z) = 0`)!
  have hcov3 : ∀ z : ZMod p × ZMod p, ∃ k ∈ lineIdx M₀,
      (a₁ Pstar k : ZMod p) * z.1 + (a₂ Pstar k : ZMod p) * z.2 +
        (((a₁ Pstar k * U₁ + a₂ Pstar k * U₂ + b Pstar k) / p : ℤ) : ZMod p) = 0 := by
    intro z
    by_contra hnone
    push Not at hnone
    let z₁ : ℤ := (z.1.val : ℤ)
    let z₂ : ℤ := (z.2.val : ℤ)
    have hd := hlocal_dvd Pstar (U₁ + p * z₁) (U₂ + p * z₂)
    let e : Fin (p * (p ^ 2 + p + 1)) → ℕ := fun k => if k ∈ lineIdx M₀ then 1 else 0
    have hsum_e : (∑ k ∈ incIdx Pstar, e k) = p := by
      simp only [e, Finset.sum_boole, Nat.cast_id]
      have hsub : (incIdx Pstar).filter (fun k => k ∈ lineIdx M₀) = lineIdx M₀ := by
        ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.symm ▸ hM₀_Pstar⟩
      rw [hsub, hline_eq M₀]
    have hnot := not_dvd_pow_prod (p := p) (incIdx Pstar)
      (fun k => a₁ Pstar k * (U₁ + p * z₁) + a₂ Pstar k * (U₂ + p * z₂) + b Pstar k) e (by
        intro k hk
        by_cases hk0 : k ∈ lineIdx M₀
        · simp only [e, hk0, ↓reduceIte, pow_one]
          let c := (a₁ Pstar k * U₁ + a₂ Pstar k * U₂ + b Pstar k) / p
          have hc := Int.mul_ediv_cancel' (hdvd0 k hk0)
          refine ⟨a₁ Pstar k * z₁ + a₂ Pstar k * z₂ + c, ?_, ?_⟩
          · rw [← intCast_zmod_ne_zero_iff]; simpa [z₁, z₂, c] using hnone k hk0
          · linear_combination -hc
        · simp only [e, hk0, ↓reduceIte, pow_zero, one_mul]
          refine ⟨a₁ Pstar k * (U₁ + p * z₁) + a₂ Pstar k * (U₂ + p * z₂) + b Pstar k, ?_, rfl⟩
          rw [← intCast_zmod_ne_zero_iff]
          have hne : (a₁ Pstar k : ZMod p) * u₀.1 + (a₂ Pstar k : ZMod p) * u₀.2 + (b Pstar k : ZMod p) ≠ 0 := by
            intro h0
            have hmem : k ∈ multSet Pstar u₀ := Finset.mem_filter.mpr ⟨hk, h0⟩
            exact hk0 (hu₀_eq ▸ hmem)
          simpa [U₁, U₂, ZMod.natCast_self] using hne)
    rw [hsum_e] at hnot
    have hexp : (incIdx Pstar).card + (p + 1) = (p + 1) ^ 2 := by rw [hinc_eq Pstar]; ring
    rw [← hexp, pow_add] at hd
    have hpos : (p : ℤ) ^ (incIdx Pstar).card ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    exact hnot ((mul_dvd_mul_iff_left hpos).mp hd)
  -- By `all_parallel_and_distinct_of_cover_card_p`, the `p` level-3 affine lines for `k ∈ lineIdx M₀`
  -- MUST BE PAIRWISE DISJOINT!
  have hline_sub_inc : ∀ k ∈ lineIdx M₀, k ∈ incIdx Pstar := by
    intro k hk
    have hk_m : k ∈ multSet Pstar u₀ := by rw [hu₀_eq]; exact hk
    exact (Finset.mem_filter.mp hk_m).1
  have hdisj3 := (all_parallel_and_distinct_of_cover_card_p (lineIdx M₀)
    (fun k => (a₁ Pstar k : ZMod p)) (fun k => (a₂ Pstar k : ZMod p))
    (fun k => (((a₁ Pstar k * U₁ + a₂ Pstar k * U₂ + b Pstar k) / p : ℤ) : ZMod p))
    (fun k hk => ha_nz Pstar k (hline_sub_inc k hk))
    (hline_eq M₀) hcov3).2
  -- BUT `k₁` and `k₂` define the EXACT SAME level-3 affine line at `Pstar`!
  -- Because `U * (a₁ k₂ * z₁ + a₂ k₂ * z₂ + c_k₂) ≡ (a₁ k₁ * z₁ + a₂ k₁ * z₂ + c_k₁) (mod p)`!
  have hcol : ∀ z : ZMod p × ZMod p,
      ((a₁ Pstar k₁ : ZMod p) * z.1 + (a₂ Pstar k₁ : ZMod p) * z.2 +
        (((a₁ Pstar k₁ * U₁ + a₂ Pstar k₁ * U₂ + b Pstar k₁) / p : ℤ) : ZMod p) = 0) →
      ((a₁ Pstar k₂ : ZMod p) * z.1 + (a₂ Pstar k₂ : ZMod p) * z.2 +
        (((a₁ Pstar k₂ * U₁ + a₂ Pstar k₂ * U₂ + b Pstar k₂) / p : ℤ) : ZMod p) = 0) := by
    intro z hz1
    -- Compute `U * dot3 (L k₂) x - dot3 (L k₁) x = p^2 * dot3 w x` at
    -- `x = Pstar.intVec + p (U₁ e₁ + U₂ e₂) + p^2 (z₁ e₁ + z₂ e₂)`!
    let z₁ : ℤ := (z.1.val : ℤ)
    let z₂ : ℤ := (z.2.val : ℤ)
    let x := Pstar.intVec + (p * (U₁ + p * z₁)) • (Pstar.chart).e1 +
      (p * (U₂ + p * z₂)) • (Pstar.chart).e2
    -- Express `dot3 (L k) x = p² * (a₁ k * z₁ + a₂ k * z₂ + c_k)` for `k ∈ {k₁, k₂}`!
    have hev : ∀ k ∈ lineIdx M₀,
        dot3 (L k) x = (p : ℤ) ^ 2 *
          (a₁ Pstar k * z₁ + a₂ Pstar k * z₂ +
            (a₁ Pstar k * U₁ + a₂ Pstar k * U₂ + b Pstar k) / p) := by
      intro k hk
      have hk_inc : k ∈ incIdx Pstar := hline_sub_inc k hk
      have h1 := hchart_eval Pstar k (U₁ + p * z₁) (U₂ + p * z₂) hk_inc
      have h2 := Int.mul_ediv_cancel' (hdvd0 k hk)
      dsimp only [x]
      linear_combination h1 - p * h2
    have hdiff_x : U * dot3 (L k₂) x - dot3 (L k₁) x = (p : ℤ) ^ 2 * dot3 w x := by
      simp only [dot3]
      have h0 := hUw 0; have h1 := hUw 1; have h2 := hUw 2
      linear_combination h0 * x 0 + h1 * x 1 + h2 * x 2
    -- Since `p ∣ dot3 w Pstar.intVec` and `x ≡ Pstar.intVec (mod p)`, `p ∣ dot3 w x`!
    have hwx_dvd : (p : ℤ) ∣ dot3 w x := by
      dsimp only [x]
      rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right]
      refine dvd_add (dvd_add hw_dvd_Pstar ?_) ?_
      · exact ⟨(U₁ + p * z₁) * dot3 w (Pstar.chart).e1, by ring⟩
      · exact ⟨(U₂ + p * z₂) * dot3 w (Pstar.chart).e2, by ring⟩
    -- Therefore `p ∣ U * B_{k₂}(z) - B_{k₁}(z)`!
    have hB_eq : U * (a₁ Pstar k₂ * z₁ + a₂ Pstar k₂ * z₂ +
          (a₁ Pstar k₂ * U₁ + a₂ Pstar k₂ * U₂ + b Pstar k₂) / p) -
        (a₁ Pstar k₁ * z₁ + a₂ Pstar k₁ * z₂ +
          (a₁ Pstar k₁ * U₁ + a₂ Pstar k₁ * U₂ + b Pstar k₁) / p) = dot3 w x := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.out.ne_zero))
      have he1 := hev k₁ hk₁
      have he2 := hev k₂ hk₂
      linear_combination U * he2.symm - he1.symm + hdiff_x
    have hB_mod : ((U * (a₁ Pstar k₂ * z₁ + a₂ Pstar k₂ * z₂ +
          (a₁ Pstar k₂ * U₁ + a₂ Pstar k₂ * U₂ + b Pstar k₂) / p) -
        (a₁ Pstar k₁ * z₁ + a₂ Pstar k₁ * z₂ +
          (a₁ Pstar k₁ * U₁ + a₂ Pstar k₁ * U₂ + b Pstar k₁) / p) : ℤ) : ZMod p) = 0 := by
      rw [hB_eq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hwx_dvd
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, z₁, z₂, Int.cast_natCast,
      ZMod.natCast_zmod_val] at hB_mod
    rw [hz1, sub_zero] at hB_mod
    exact (mul_eq_zero.mp hB_mod).resolve_left ((intCast_zmod_ne_zero_iff U).mpr hU_ndvd)
  -- Pick ANY point `z` on `B_{k₁}(z) = 0`: both `k₁` and `k₂` vanish there, contradicting `hdisj3`!
  have hcard1 := card_affine_line_zeros
    (ha_nz Pstar k₁ (hline_sub_inc k₁ hk₁))
    (b := (((a₁ Pstar k₁ * U₁ + a₂ Pstar k₁ * U₂ + b Pstar k₁) / p : ℤ) : ZMod p))
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hcard1]; exact hp.out.pos)
  have hz1 := (Finset.mem_filter.mp hz).2
  exact hdisj3 k₁ hk₁ k₂ hk₂ hk12_ne z ⟨hz1, hcol z hz1⟩

end TernaryUpperBound

section RankReduction

variable {p : ℕ} [hp : Fact p.Prime]

/-- **One-step rank reduction (`r + 1 → r`, for `r ≥ 3`)**:
Given `d_p = p(p² + p + 1)` `p`-primitive linear forms in `r + 1` variables (`3 ≤ r`),
there exists a linear embedding `ι : (Fin r → ℤ) → (Fin (r + 1) → ℤ)` whose pullbacks are all
still `p`-primitive! -/
lemma rank_reduction_step {r : ℕ} (hr : 3 ≤ r)
    (L : Fin (p * (p ^ 2 + p + 1)) → (Fin (r + 1) → ℤ))
    (hprim : ∀ k, ∃ i, ¬ (p : ℤ) ∣ L k i) :
    ∃ (L' : Fin (p * (p ^ 2 + p + 1)) → (Fin r → ℤ))
      (ι : (Fin r → ℤ) → (Fin (r + 1) → ℤ)),
      (∀ k, ∃ t, ¬ (p : ℤ) ∣ L' k t) ∧
      (∀ k y, (∑ i, L k i * ι y i) = ∑ t, L' k t * y t) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  -- Count nonzero vectors `w : Fin (r + 1) → ZMod p` proportional to some `L k mod p`.
  let Lmod : Fin (p * (p ^ 2 + p + 1)) → (Fin (r + 1) → ZMod p) := fun k i => (L k i : ZMod p)
  have hLmod_ne : ∀ k, Lmod k ≠ 0 := by
    intro k h0
    obtain ⟨i, hi⟩ := hprim k
    exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i))
  let bad : Finset (Fin (r + 1) → ZMod p) :=
    Finset.univ.biUnion (fun k : Fin (p * (p ^ 2 + p + 1)) =>
      ((Finset.univ : Finset (ZMod p)).erase 0).image (fun c => c • Lmod k))
  have hbad_card : bad.card ≤ p * (p ^ 2 + p + 1) * (p - 1) := by
    calc
      bad.card ≤ ∑ _k : Fin (p * (p ^ 2 + p + 1)),
          (((Finset.univ : Finset (ZMod p)).erase 0).image (fun c => c • Lmod _k)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin (p * (p ^ 2 + p + 1)), ((Finset.univ : Finset (ZMod p)).erase 0).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = p * (p ^ 2 + p + 1) * (p - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]
  let nonzeros : Finset (Fin (r + 1) → ZMod p) := Finset.univ.erase 0
  have hnz_card : nonzeros.card = p ^ (r + 1) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi_const,
      ZMod.card]
  have hlt_nz : bad.card < nonzeros.card := by
    have hpow : p ^ 4 ≤ p ^ (r + 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
    have hcalc : p * (p ^ 2 + p + 1) * (p - 1) < p ^ 4 - 1 := by
      have h1 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp.out.pos
      zify [show 1 ≤ p by omega, h1]
      nlinarith
    omega
  obtain ⟨w0, hw0_nz, hw0_notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nz
  have hw0_ne : w0 ≠ 0 := Finset.ne_of_mem_erase hw0_nz
  -- Find a nonzero coordinate `j₀` of `w0` and normalize `w := (w0 j₀)⁻¹ • w0` so `w j₀ = 1`.
  have hex_j : ∃ j₀ : Fin (r + 1), w0 j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw0_ne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let w : Fin (r + 1) → ZMod p := (w0 j₀)⁻¹ • w0
  have hw_j₀ : w j₀ = 1 := by simp [w, inv_mul_cancel₀ hj₀]
  have hw_not_prop : ∀ k (c : ZMod p), c ≠ 0 → w ≠ c • Lmod k := by
    intro k c hc heq
    apply hw0_notbad
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨w0 j₀ * c, Finset.mem_erase.mpr ⟨mul_ne_zero hj₀ hc, Finset.mem_univ _⟩, ?_⟩
    rw [mul_smul, ← heq]
    simp [w, smul_smul, mul_inv_cancel₀ hj₀]
  -- Lift `w` to integers `W : Fin (r + 1) → ℤ` with `W j₀ = 1`.
  let W : Fin (r + 1) → ℤ := fun i => if i = j₀ then 1 else ((w i).val : ℤ)
  have hW_mod : ∀ i, (W i : ZMod p) = w i := by
    intro i
    by_cases hi : i = j₀
    · subst hi; simp [W, hw_j₀]
    · simp [W, hi]
  -- Define `L' k t := L k (j₀.succAbove t) - L k j₀ * W (j₀.succAbove t)` and the embedding `ι`!
  let L' : Fin (p * (p ^ 2 + p + 1)) → (Fin r → ℤ) :=
    fun k t => L k (j₀.succAbove t) - L k j₀ * W (j₀.succAbove t)
  let ι : (Fin r → ℤ) → (Fin (r + 1) → ℤ) :=
    fun y => j₀.insertNth (-(∑ t : Fin r, W (j₀.succAbove t) * y t)) y
  refine ⟨L', ι, ?_, ?_⟩
  · intro k
    by_contra h
    push Not at h
    -- If `p ∣ L' k t` for all `t`, then `Lmod k = Lmod k j₀ • w`, contradicting `hw_not_prop`!
    have hprop : Lmod k = (Lmod k j₀) • w := by
      funext i
      by_cases hi : i = j₀
      · subst hi; simp [hw_j₀]
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
        have h0 : ((L' k t : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h t)
        simp only [L', Int.cast_sub, Int.cast_mul, hW_mod] at h0
        exact sub_eq_zero.mp h0
    have hcj : Lmod k j₀ ≠ 0 := by
      intro hz; apply hLmod_ne k; rw [hprop, hz, zero_smul]
    apply hw_not_prop k (Lmod k j₀)⁻¹ (inv_ne_zero hcj)
    rw [congrArg ((Lmod k j₀)⁻¹ • ·) hprop, smul_smul, inv_mul_cancel₀ hcj, one_smul]
  · intro k y
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [ι, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, L']
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => by ring)

/-- **Main Theorem of `SplitUpperBound.lean` (All Primes `p ≥ 2`, All Ranks `r ≥ 3`)**:
No product of `d_p = p (p² + p + 1)` `p`-primitive integral linear forms in `r ≥ 3` variables
is everywhere divisible by `p ^ ((p + 1) ^ 2)`. -/
theorem split_upper_bound {r : ℕ} (hr : 3 ≤ r)
    (L : Fin (p * (p ^ 2 + p + 1)) → (Fin r → ℤ))
    (hprim : ∀ k, ∃ i, ¬ (p : ℤ) ∣ L k i) :
    ∃ x : Fin r → ℤ, ¬ (p : ℤ) ^ ((p + 1) ^ 2) ∣ ∏ k, ∑ i, L k i * x i := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr3 : r = 2
    · subst hr3
      obtain ⟨x, hx⟩ := split_upper_bound_three (p := p) L hprim
      refine ⟨x, ?_⟩
      convert hx using 2
      exact Finset.prod_congr rfl (fun k _ => by simp [dot3, Fin.sum_univ_three])
    · have hr_ge : 3 ≤ r := by omega
      obtain ⟨L', ι, hprim', heval⟩ := rank_reduction_step (p := p) hr_ge L hprim
      obtain ⟨y, hy⟩ := ih hr_ge L' hprim'
      refine ⟨ι y, ?_⟩
      rwa [Finset.prod_congr rfl (fun k _ => heval k y)]

end RankReduction

end MathDiscovery.SchinzelAllPrime
