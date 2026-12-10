import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Explicit Projective Plane `PG(2, p)` and Singer Matching Partition

Provides a completely explicit, `p`-uniform (all primes `p ≥ 2`) model of the projective plane
`PG(2, p)` with:
- canonical unit-pivot integer representatives and exact `GL₃(ℤ)` local charts at every point,
- explicit `Option (ZMod p)` parameterization of the `p + 1` lines through any point,
- incidence uniqueness (`two points → unique line`, `two lines → unique point`), and
- an explicit partition of all `(p + 1)(p² + p + 1)` point–line incidences into `p + 1`
  edge-disjoint perfect matchings via `GaloisField p 3`.
-/

namespace MathDiscovery.SchinzelAllPrime

open Finset

section Basic

variable {R : Type*} [CommRing R]

/-- Standard dot product on `Fin 3 → R`. -/
def dot3 (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma dot3_comm (u v : Fin 3 → R) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_add_left (u v w : Fin 3 → R) : dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_add_right (u v w : Fin 3 → R) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_smul_left (c : R) (u v : Fin 3 → R) : dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_smul_right (c : R) (u v : Fin 3 → R) : dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_map {S : Type*} [CommRing S] (f : R →+* S) (u v : Fin 3 → R) :
    dot3 (fun i => f (u i)) (fun i => f (v i)) = f (dot3 u v) := by
  simp only [dot3, map_add, map_mul]

/-- Cross product on `Fin 3 → R`. -/
def cross3 (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma dot3_cross3_left (u v : Fin 3 → R) : dot3 (cross3 u v) u = 0 := by
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma dot3_cross3_right (u v : Fin 3 → R) : dot3 (cross3 u v) v = 0 := by
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end Basic

/-- Canonical representatives of points (and dually lines) of `PG(2, p)`:
first nonzero coordinate equals `1`. -/
inductive P2 (p : ℕ) : Type
  | aff (a b : ZMod p) : P2 p
  | inf₁ (b : ZMod p) : P2 p
  | inf₂ : P2 p
  deriving DecidableEq

namespace P2

variable {p : ℕ}

/-- Explicit equivalence `P2 p ≃ (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit`. -/
def equivSum (p : ℕ) : P2 p ≃ (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit) where
  toFun
    | aff a b => Sum.inl (a, b)
    | inf₁ b => Sum.inr (Sum.inl b)
    | inf₂ => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (a, b) => aff a b
    | Sum.inr (Sum.inl b) => inf₁ b
    | Sum.inr (Sum.inr ()) => inf₂
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | b | ⟨⟩ <;> rfl

instance [NeZero p] : Fintype (P2 p) :=
  Fintype.ofEquiv _ (equivSum p).symm

lemma card_P2 [NeZero p] : Fintype.card (P2 p) = p ^ 2 + p + 1 := by
  rw [Fintype.card_congr (equivSum p)]
  simp [ZMod.card, sq, add_assoc]

/-- Canonical vector in `(ZMod p)^3` with first nonzero coordinate equal to `1`. -/
def vec : P2 p → (Fin 3 → ZMod p)
  | aff a b => ![1, a, b]
  | inf₁ b => ![0, 1, b]
  | inf₂ => ![0, 0, 1]

/-- Canonical integer lift in `ℤ^3` with first nonzero coordinate equal to `1`. -/
def intVec : P2 p → (Fin 3 → ℤ)
  | aff a b => ![1, (a.val : ℤ), (b.val : ℤ)]
  | inf₁ b => ![0, 1, (b.val : ℤ)]
  | inf₂ => ![0, 0, 1]

lemma intVec_cast [NeZero p] (P : P2 p) (i : Fin 3) :
    ((P.intVec i : ℤ) : ZMod p) = P.vec i := by
  cases P <;> fin_cases i <;> simp [intVec, vec]

lemma intVec_cast_fun [NeZero p] (P : P2 p) :
    (fun i => ((P.intVec i : ℤ) : ZMod p)) = P.vec :=
  funext (intVec_cast P)

lemma vec_ne_zero [Fact p.Prime] (P : P2 p) : P.vec ≠ 0 := by
  intro h
  cases P with
  | aff a b =>
    have h0 := congrFun h 0
    simp [vec] at h0
  | inf₁ b =>
    have h1 := congrFun h 1
    simp [vec] at h1
  | inf₂ =>
    have h2 := congrFun h 2
    simp [vec] at h2

lemma eq_of_smul_vec_eq [Fact p.Prime] {P Q : P2 p} {c : ZMod p} (hc : c ≠ 0)
    (h : c • P.vec = Q.vec) : P = Q ∧ c = 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases P <;> cases Q <;> simp [vec] at h0 h1 h2
  · subst h0; simp at h1 h2; exact ⟨by subst h1; subst h2; rfl, rfl⟩
  · exact absurd h0 hc
  · exact absurd h0 hc
  · subst h1; simp at h2; exact ⟨by subst h2; rfl, rfl⟩
  · exact absurd h1 hc
  · exact ⟨rfl, h2⟩

lemma vec_injective [Fact p.Prime] : Function.Injective (vec (p := p)) := by
  intro P Q h
  exact (eq_of_smul_vec_eq (c := 1) one_ne_zero (by simpa using h)).1

/-- Normalize a nonzero vector in `(ZMod p)^3` to its canonical `P2 p` point. -/
noncomputable def ofVec [Fact p.Prime] (v : Fin 3 → ZMod p) : P2 p :=
  if v 0 ≠ 0 then aff ((v 0)⁻¹ * v 1) ((v 0)⁻¹ * v 2)
  else if v 1 ≠ 0 then inf₁ ((v 1)⁻¹ * v 2)
  else inf₂

/-- Leading unit scalar of a nonzero vector in `(ZMod p)^3`. -/
noncomputable def leadScalar [Fact p.Prime] (v : Fin 3 → ZMod p) : ZMod p :=
  if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2

lemma leadScalar_ne_zero [Fact p.Prime] {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    leadScalar v ≠ 0 := by
  unfold leadScalar
  by_cases h0 : v 0 ≠ 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : v 1 ≠ 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      intro h2
      apply hv
      funext i; fin_cases i
      · exact not_not.mp h0
      · exact not_not.mp h1
      · exact h2

lemma leadScalar_smul_ofVec [Fact p.Prime] {v : Fin 3 → ZMod p} (_hv : v ≠ 0) :
    leadScalar v • (ofVec v).vec = v := by
  unfold leadScalar ofVec
  split_ifs with h0 h1
  · funext i; fin_cases i
    · simp [vec]
    · simp [vec, mul_inv_cancel_left₀ h0]
    · simp [vec, mul_inv_cancel_left₀ h0]
  · have h0' : v 0 = 0 := not_not.mp h0
    funext i; fin_cases i
    · simp [vec, h0']
    · simp [vec]
    · simp [vec, mul_inv_cancel_left₀ h1]
  · have h0' : v 0 = 0 := not_not.mp h0
    have h1' : v 1 = 0 := not_not.mp h1
    funext i; fin_cases i <;> simp [vec, h0', h1']

lemma exists_unique_ofVec [Fact p.Prime] {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    ∃! P : P2 p, ∃ c : ZMod p, c ≠ 0 ∧ c • P.vec = v := by
  refine ⟨ofVec v, ⟨leadScalar v, leadScalar_ne_zero hv, leadScalar_smul_ofVec hv⟩, ?_⟩
  rintro Q ⟨c, hc, hQ⟩
  have h1 : (leadScalar v)⁻¹ • (c • Q.vec) = (ofVec v).vec := by
    rw [hQ]
    have hs := leadScalar_smul_ofVec hv
    calc (leadScalar v)⁻¹ • v
        = (leadScalar v)⁻¹ • (leadScalar v • (ofVec v).vec) := by rw [hs]
      _ = ((leadScalar v)⁻¹ * leadScalar v) • (ofVec v).vec := by rw [smul_smul]
      _ = (ofVec v).vec := by rw [inv_mul_cancel₀ (leadScalar_ne_zero hv), one_smul]
  rw [smul_smul] at h1
  exact (eq_of_smul_vec_eq (mul_ne_zero (inv_ne_zero (leadScalar_ne_zero hv)) hc) h1).1

lemma ofVec_smul [Fact p.Prime] {v : Fin 3 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (hv : v ≠ 0) :
    ofVec (c • v) = ofVec v := by
  have hcv : c • v ≠ 0 := smul_ne_zero hc hv
  have h1 : (c * leadScalar v) • (ofVec v).vec = c • v := by
    rw [mul_smul, leadScalar_smul_ofVec hv]
  have h2 := (exists_unique_ofVec hcv).unique
    ⟨leadScalar (c • v), leadScalar_ne_zero hcv, leadScalar_smul_ofVec hcv⟩
    ⟨c * leadScalar v, mul_ne_zero hc (leadScalar_ne_zero hv), h1⟩
  exact h2

lemma ofVec_vec [Fact p.Prime] (P : P2 p) : ofVec P.vec = P := by
  have h := (exists_unique_ofVec (vec_ne_zero P)).unique
    ⟨leadScalar P.vec, leadScalar_ne_zero (vec_ne_zero P), leadScalar_smul_ofVec (vec_ne_zero P)⟩
    ⟨1, one_ne_zero, one_smul _ _⟩
  exact h

/-- Projective incidence between a line `L` and a point `P`. -/
def incident (L P : P2 p) : Prop :=
  dot3 L.vec P.vec = 0

instance (L P : P2 p) : Decidable (incident L P) :=
  inferInstanceAs (Decidable (dot3 L.vec P.vec = 0))

lemma incident_comm (L P : P2 p) : incident L P ↔ incident P L := by
  simp only [incident, dot3_comm]

/-- Explicit `GL₃(ℤ)` local chart at `P : P2 p`:
basis `(P.intVec, e1, e2)` and exact dual linear functionals `(y0, y1, y2)`. -/
structure LocalChart (P : P2 p) where
  e1 : Fin 3 → ℤ
  e2 : Fin 3 → ℤ
  y0 : Fin 3 → ℤ
  y1 : Fin 3 → ℤ
  y2 : Fin 3 → ℤ
  dot_y0_P : dot3 y0 P.intVec = 1
  dot_y1_P : dot3 y1 P.intVec = 0
  dot_y2_P : dot3 y2 P.intVec = 0
  dot_y0_e1 : dot3 y0 e1 = 0
  dot_y1_e1 : dot3 y1 e1 = 1
  dot_y2_e1 : dot3 y2 e1 = 0
  dot_y0_e2 : dot3 y0 e2 = 0
  dot_y1_e2 : dot3 y1 e2 = 0
  dot_y2_e2 : dot3 y2 e2 = 1
  reconstruct : ∀ x : Fin 3 → ℤ, x = dot3 y0 x • P.intVec + dot3 y1 x • e1 + dot3 y2 x • e2
  y0_mod_line : P2 p
  y0_cast : ∀ i : Fin 3, ((y0 i : ℤ) : ZMod p) = y0_mod_line.vec i

/-- Canonical `GL₃(ℤ)` local chart for every `P : P2 p`. -/
def chart [NeZero p] (P : P2 p) : LocalChart P :=
  match P with
  | aff a b =>
    { e1 := ![0, 1, 0]
      e2 := ![0, 0, 1]
      y0 := ![1, 0, 0]
      y1 := ![-(a.val : ℤ), 1, 0]
      y2 := ![-(b.val : ℤ), 0, 1]
      dot_y0_P := by simp [dot3, intVec]
      dot_y1_P := by simp [dot3, intVec]
      dot_y2_P := by simp [dot3, intVec]
      dot_y0_e1 := by simp [dot3]
      dot_y1_e1 := by simp [dot3]
      dot_y2_e1 := by simp [dot3]
      dot_y0_e2 := by simp [dot3]
      dot_y1_e2 := by simp [dot3]
      dot_y2_e2 := by simp [dot3]
      reconstruct := fun x => by
        funext i; fin_cases i
        · simp [dot3, intVec]
        · simp [dot3, intVec]; ring
        · simp [dot3, intVec]; ring
      y0_mod_line := aff 0 0
      y0_cast := fun i => by fin_cases i <;> simp [vec] }
  | inf₁ b =>
    { e1 := ![1, 0, 0]
      e2 := ![0, 0, 1]
      y0 := ![0, 1, 0]
      y1 := ![1, 0, 0]
      y2 := ![0, -(b.val : ℤ), 1]
      dot_y0_P := by simp [dot3, intVec]
      dot_y1_P := by simp [dot3, intVec]
      dot_y2_P := by simp [dot3, intVec]
      dot_y0_e1 := by simp [dot3]
      dot_y1_e1 := by simp [dot3]
      dot_y2_e1 := by simp [dot3]
      dot_y0_e2 := by simp [dot3]
      dot_y1_e2 := by simp [dot3]
      dot_y2_e2 := by simp [dot3]
      reconstruct := fun x => by
        funext i; fin_cases i
        · simp [dot3, intVec]
        · simp [dot3, intVec]
        · simp [dot3, intVec]; ring
      y0_mod_line := inf₁ 0
      y0_cast := fun i => by fin_cases i <;> simp [vec] }
  | inf₂ =>
    { e1 := ![1, 0, 0]
      e2 := ![0, 1, 0]
      y0 := ![0, 0, 1]
      y1 := ![1, 0, 0]
      y2 := ![0, 1, 0]
      dot_y0_P := by simp [dot3, intVec]
      dot_y1_P := by simp [dot3, intVec]
      dot_y2_P := by simp [dot3, intVec]
      dot_y0_e1 := by simp [dot3]
      dot_y1_e1 := by simp [dot3]
      dot_y2_e1 := by simp [dot3]
      dot_y0_e2 := by simp [dot3]
      dot_y1_e2 := by simp [dot3]
      dot_y2_e2 := by simp [dot3]
      reconstruct := fun x => by
        funext i; fin_cases i <;> simp [dot3, intVec]
      y0_mod_line := inf₂
      y0_cast := fun i => by fin_cases i <;> simp [vec] }

lemma chart_y0_not_incident [Fact p.Prime] (P : P2 p) :
    ¬ incident (chart P).y0_mod_line P := by
  unfold incident
  have h : dot3 (chart P).y0_mod_line.vec P.vec = 1 := by
    have hc := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y0_P
    rw [← dot3_map] at hc
    simpa only [Int.coe_castRingHom, (chart P).y0_cast, intVec_cast, map_one] using hc
  rw [h]
  exact one_ne_zero

/-- Any `x : Fin 3 → ℤ` whose mod-`p` reduction is nonzero with class `P` satisfies:
`y0·x` is a `p`-unit and `y1·x`, `y2·x` are divisible by `p`. -/
lemma chart_coords_of_ofVec [Fact p.Prime] (P : P2 p) (x : Fin 3 → ℤ)
    (hx_nz : (fun i => (x i : ZMod p)) ≠ 0)
    (hxP : ofVec (fun i => (x i : ZMod p)) = P) :
    ¬ ((p : ℤ) ∣ dot3 (chart P).y0 x) ∧
      ((p : ℤ) ∣ dot3 (chart P).y1 x) ∧
      ((p : ℤ) ∣ dot3 (chart P).y2 x) := by
  let xv : Fin 3 → ZMod p := fun i => (x i : ZMod p)
  have hsmul : leadScalar xv • P.vec = xv := by
    rw [← hxP]; exact leadScalar_smul_ofVec hx_nz
  have hlead : leadScalar xv ≠ 0 := leadScalar_ne_zero hx_nz
  have hcast_dot (y : Fin 3 → ℤ) :
      ((dot3 y x : ℤ) : ZMod p) = leadScalar xv * ((dot3 y P.intVec : ℤ) : ZMod p) := by
    have h1 := (dot3_map (Int.castRingHom (ZMod p)) y x).symm
    have h2 := (dot3_map (Int.castRingHom (ZMod p)) y P.intVec).symm
    simp only [Int.coe_castRingHom] at h1 h2
    rw [h1, h2]
    change dot3 (fun i => (y i : ZMod p)) xv =
      leadScalar xv * dot3 (fun i => (y i : ZMod p)) (fun i => (P.intVec i : ZMod p))
    conv_lhs => rw [← hsmul]
    rw [dot3_smul_right, intVec_cast_fun]
  refine ⟨?_, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast_dot, (chart P).dot_y0_P]
    simpa using hlead
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast_dot, (chart P).dot_y1_P]
    simp
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast_dot, (chart P).dot_y2_P]
    simp

/-- Local slope vector `(L·e1, L·e2)` in `(ZMod p)^2` for a line `L` in the chart of `P`. -/
def localSlope [NeZero p] (P L : P2 p) : ZMod p × ZMod p :=
  (dot3 L.vec (fun i => ((chart P).e1 i : ZMod p)),
   dot3 L.vec (fun i => ((chart P).e2 i : ZMod p)))

/-- Reconstruction of any vector `v : Fin 3 → ZMod p` from its chart dual coordinates at `P`. -/
lemma chart_reconstruct_zmod [NeZero p] (P : P2 p) (v : Fin 3 → ZMod p) :
    dot3 v (fun i => ((chart P).y0 i : ZMod p)) =
      dot3 v (chart P).y0_mod_line.vec := by
  simp only [(chart P).y0_cast]

/-- Given a slope `(s1, s2)` in `(ZMod p)^2`, construct the linear form `s1 * y1 + s2 * y2`
in `(ZMod p)^3`, which vanishes at `P` and has local slope `(s1, s2)` at `P`. -/
def slopeVec [NeZero p] (P : P2 p) (s1 s2 : ZMod p) : Fin 3 → ZMod p :=
  fun i => s1 * ((chart P).y1 i : ZMod p) + s2 * ((chart P).y2 i : ZMod p)

lemma dot3_slopeVec_P [NeZero p] (P : P2 p) (s1 s2 : ZMod p) :
    dot3 (slopeVec P s1 s2) P.vec = 0 := by
  have h1 := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y1_P
  have h2 := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y2_P
  rw [← dot3_map] at h1 h2
  simp only [Int.coe_castRingHom, intVec_cast, map_zero] at h1 h2
  change dot3 (s1 • (fun i => ((chart P).y1 i : ZMod p)) +
      s2 • (fun i => ((chart P).y2 i : ZMod p))) P.vec = 0
  rw [dot3_add_left, dot3_smul_left, dot3_smul_left, h1, h2]
  ring

lemma dot3_slopeVec_e1 [NeZero p] (P : P2 p) (s1 s2 : ZMod p) :
    dot3 (slopeVec P s1 s2) (fun i => ((chart P).e1 i : ZMod p)) = s1 := by
  have h1 := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y1_e1
  have h2 := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y2_e1
  rw [← dot3_map] at h1 h2
  simp only [Int.coe_castRingHom, map_one, map_zero] at h1 h2
  change dot3 (s1 • (fun i => ((chart P).y1 i : ZMod p)) +
      s2 • (fun i => ((chart P).y2 i : ZMod p))) (fun i => ((chart P).e1 i : ZMod p)) = s1
  rw [dot3_add_left, dot3_smul_left, dot3_smul_left, h1, h2]
  ring

lemma dot3_slopeVec_e2 [NeZero p] (P : P2 p) (s1 s2 : ZMod p) :
    dot3 (slopeVec P s1 s2) (fun i => ((chart P).e2 i : ZMod p)) = s2 := by
  have h1 := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y1_e2
  have h2 := congrArg (Int.castRingHom (ZMod p)) (chart P).dot_y2_e2
  rw [← dot3_map] at h1 h2
  simp only [Int.coe_castRingHom, map_one, map_zero] at h1 h2
  change dot3 (s1 • (fun i => ((chart P).y1 i : ZMod p)) +
      s2 • (fun i => ((chart P).y2 i : ZMod p))) (fun i => ((chart P).e2 i : ZMod p)) = s2
  rw [dot3_add_left, dot3_smul_left, dot3_smul_left, h1, h2]
  ring

lemma slopeVec_ne_zero [NeZero p] (P : P2 p) {s1 s2 : ZMod p} (h : s1 ≠ 0 ∨ s2 ≠ 0) :
    slopeVec P s1 s2 ≠ 0 := by
  intro hz
  rcases h with h1 | h2
  · have := dot3_slopeVec_e1 P s1 s2
    rw [hz] at this; simp [dot3] at this; exact h1 this.symm
  · have := dot3_slopeVec_e2 P s1 s2
    rw [hz] at this; simp [dot3] at this; exact h2 this.symm

/-- Every vector `w : Fin 3 → ZMod p` equals `(w·P) y0 + (w·e1) y1 + (w·e2) y2`. -/
lemma dual_reconstruct_zmod [NeZero p] (P : P2 p) (w : Fin 3 → ZMod p) :
    w = fun i =>
      dot3 w P.vec * ((chart P).y0 i : ZMod p) +
      dot3 w (fun j => ((chart P).e1 j : ZMod p)) * ((chart P).y1 i : ZMod p) +
      dot3 w (fun j => ((chart P).e2 j : ZMod p)) * ((chart P).y2 i : ZMod p) := by
  funext i
  let ei : Fin 3 → ℤ := fun j => if j = i then 1 else 0
  have hrec := (chart P).reconstruct ei
  have heq := congrArg (fun u : Fin 3 → ℤ => dot3 w (fun j => (u j : ZMod p))) hrec
  have hlhs : dot3 w (fun j => (ei j : ZMod p)) = w i := by
    fin_cases i <;> simp [dot3, ei]
  have hdot_y (y : Fin 3 → ℤ) : ((dot3 y ei : ℤ) : ZMod p) = (y i : ZMod p) := by
    fin_cases i <;> simp [dot3, ei]
  rw [hlhs] at heq
  rw [heq]
  have hsplit :
      (fun j => (((dot3 (chart P).y0 ei • P.intVec + dot3 (chart P).y1 ei • (chart P).e1 +
        dot3 (chart P).y2 ei • (chart P).e2) j : ℤ) : ZMod p)) =
      ((chart P).y0 i : ZMod p) • P.vec +
      ((chart P).y1 i : ZMod p) • (fun j => ((chart P).e1 j : ZMod p)) +
      ((chart P).y2 i : ZMod p) • (fun j => ((chart P).e2 j : ZMod p)) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      hdot_y, intVec_cast]
  rw [hsplit, dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right]
  ring

/-- Canonical `Option (ZMod p)` slope: `none ↦ (1, 0)`, `some t ↦ (t, 1)`. -/
def canonSlope : Option (ZMod p) → ZMod p × ZMod p
  | none => (1, 0)
  | some t => (t, 1)

lemma canonSlope_ne_zero [Fact p.Prime] (k : Option (ZMod p)) :
    (canonSlope k).1 ≠ 0 ∨ (canonSlope k).2 ≠ 0 := by
  cases k <;> simp [canonSlope]

/-- The line through `P` with canonical local slope `k : Option (ZMod p)`. -/
noncomputable def lineOfSlope [Fact p.Prime] (P : P2 p) (k : Option (ZMod p)) : P2 p :=
  ofVec (slopeVec P (canonSlope k).1 (canonSlope k).2)

lemma lineOfSlope_incident [Fact p.Prime] (P : P2 p) (k : Option (ZMod p)) :
    incident (lineOfSlope P k) P := by
  unfold incident lineOfSlope
  have hne := slopeVec_ne_zero P (canonSlope_ne_zero k)
  have hsmul := leadScalar_smul_ofVec hne
  have h0 : dot3 (leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2) •
      (ofVec (slopeVec P (canonSlope k).1 (canonSlope k).2)).vec) P.vec = 0 := by
    rw [hsmul]; exact dot3_slopeVec_P P _ _
  rw [dot3_smul_left] at h0
  exact (mul_eq_zero.mp h0).resolve_left (leadScalar_ne_zero hne)

/-- The nonzero scalar `μ` relating `localSlope P (lineOfSlope P k)` to `canonSlope k`. -/
noncomputable def lineOfSlopeScalar [Fact p.Prime] (P : P2 p) (k : Option (ZMod p)) : ZMod p :=
  (leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2))⁻¹

lemma lineOfSlopeScalar_ne_zero [Fact p.Prime] (P : P2 p) (k : Option (ZMod p)) :
    lineOfSlopeScalar P k ≠ 0 :=
  inv_ne_zero (leadScalar_ne_zero (slopeVec_ne_zero P (canonSlope_ne_zero k)))

lemma localSlope_lineOfSlope [Fact p.Prime] (P : P2 p) (k : Option (ZMod p)) :
    localSlope P (lineOfSlope P k) =
      (lineOfSlopeScalar P k * (canonSlope k).1, lineOfSlopeScalar P k * (canonSlope k).2) := by
  unfold localSlope lineOfSlope lineOfSlopeScalar
  have hne := slopeVec_ne_zero P (canonSlope_ne_zero k)
  have hlead := leadScalar_ne_zero hne
  have hvec : (ofVec (slopeVec P (canonSlope k).1 (canonSlope k).2)).vec =
      (leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2))⁻¹ •
        slopeVec P (canonSlope k).1 (canonSlope k).2 := by
    have hs := leadScalar_smul_ofVec hne
    calc (ofVec (slopeVec P (canonSlope k).1 (canonSlope k).2)).vec
        = ((leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2))⁻¹ *
            leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2)) •
            (ofVec (slopeVec P (canonSlope k).1 (canonSlope k).2)).vec := by
              rw [inv_mul_cancel₀ hlead, one_smul]
      _ = (leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2))⁻¹ •
            (leadScalar (slopeVec P (canonSlope k).1 (canonSlope k).2) •
              (ofVec (slopeVec P (canonSlope k).1 (canonSlope k).2)).vec) := by rw [mul_smul]
      _ = _ := by rw [hs]
  rw [hvec, dot3_smul_left, dot3_smul_left, dot3_slopeVec_e1, dot3_slopeVec_e2]

/-- Explicit bijection between `Option (ZMod p)` and the lines through `P`. -/
noncomputable def linesThroughEquiv [Fact p.Prime] (P : P2 p) :
    Option (ZMod p) ≃ { L : P2 p // incident L P } := by
  refine Equiv.ofBijective (fun k => ⟨lineOfSlope P k, lineOfSlope_incident P k⟩) ⟨?_, ?_⟩
  · intro k₁ k₂ h
    have heq : lineOfSlope P k₁ = lineOfSlope P k₂ := congrArg Subtype.val h
    have hs := congrArg (localSlope P) heq
    rw [localSlope_lineOfSlope, localSlope_lineOfSlope] at hs
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    have hμ1 := lineOfSlopeScalar_ne_zero P k₁
    have hμ2 := lineOfSlopeScalar_ne_zero P k₂
    cases k₁ with
    | none =>
      cases k₂ with
      | none => rfl
      | some t => simp [canonSlope] at h2; exact absurd h2.symm hμ2
    | some t₁ =>
      cases k₂ with
      | none => simp [canonSlope] at h2; exact absurd h2 hμ1
      | some t₂ =>
        simp [canonSlope] at h1 h2
        rw [h2] at h1
        exact congrArg some (mul_left_cancel₀ hμ2 h1)
  · rintro ⟨L, hLP⟩
    let s := localSlope P L
    have hLvec : L.vec = slopeVec P s.1 s.2 := by
      have hr := dual_reconstruct_zmod P L.vec
      rw [hLP] at hr
      funext i
      have hri := congrFun hr i
      simpa [slopeVec, s, localSlope] using hri
    have hs_nz : s.1 ≠ 0 ∨ s.2 ≠ 0 := by
      by_contra h
      push Not at h
      apply vec_ne_zero L
      rw [hLvec, h.1, h.2]
      funext i; simp [slopeVec]
    by_cases hs2 : s.2 = 0
    · refine ⟨none, Subtype.ext ?_⟩
      have hs1 : s.1 ≠ 0 := hs_nz.resolve_right (not_not.mpr hs2)
      change ofVec (slopeVec P 1 0) = L
      have hsm : s.1 • slopeVec P 1 0 = L.vec := by
        rw [hLvec, hs2]; funext i; simp [slopeVec]
      rw [← ofVec_smul hs1 (slopeVec_ne_zero P (Or.inl one_ne_zero)), hsm, ofVec_vec]
    · refine ⟨some (s.2⁻¹ * s.1), Subtype.ext ?_⟩
      change ofVec (slopeVec P (s.2⁻¹ * s.1) 1) = L
      have hsm : s.2 • slopeVec P (s.2⁻¹ * s.1) 1 = L.vec := by
        rw [hLvec]; funext i; simp only [Pi.smul_apply, smul_eq_mul, slopeVec]
        rw [mul_add, ← mul_assoc, mul_inv_cancel_left₀ hs2, one_mul]
      rw [← ofVec_smul hs2 (slopeVec_ne_zero P (Or.inr one_ne_zero)), hsm, ofVec_vec]

/-- Finset of all lines incident to `P`. -/
def linesThrough [NeZero p] (P : P2 p) : Finset (P2 p) :=
  univ.filter (fun L => incident L P)

/-- Finset of all lines NOT incident to `P`. -/
def linesNotThrough [NeZero p] (P : P2 p) : Finset (P2 p) :=
  univ.filter (fun L => ¬ incident L P)

/-- Finset of all points incident to `L`. -/
def ptsOn [NeZero p] (L : P2 p) : Finset (P2 p) :=
  univ.filter (fun P => incident L P)

lemma ptsOn_eq_linesThrough [NeZero p] (L : P2 p) : ptsOn L = linesThrough L := by
  ext P; simp [ptsOn, linesThrough, incident_comm]

lemma card_linesThrough [Fact p.Prime] (P : P2 p) : (linesThrough P).card = p + 1 := by
  have h1 : (linesThrough P).card = Fintype.card { L : P2 p // incident L P } := by
    rw [Fintype.card_subtype]; rfl
  rw [h1, ← Fintype.card_congr (linesThroughEquiv P)]
  simp [ZMod.card]

lemma card_ptsOn [Fact p.Prime] (L : P2 p) : (ptsOn L).card = p + 1 := by
  rw [ptsOn_eq_linesThrough, card_linesThrough]

lemma card_linesNotThrough [Fact p.Prime] (P : P2 p) : (linesNotThrough P).card = p ^ 2 := by
  have hsum : (linesThrough P).card + (linesNotThrough P).card = Fintype.card (P2 p) := by
    simpa [linesThrough, linesNotThrough] using
      Finset.card_filter_add_card_filter_not (s := (univ : Finset (P2 p)))
        (p := fun L => incident L P)
  rw [card_linesThrough, card_P2] at hsum
  omega

/-- Two distinct points in `PG(2, p)` determine a unique joining line. -/
lemma exists_unique_joining_line [Fact p.Prime] {P Q : P2 p} (hPQ : P ≠ Q) :
    ∃! L : P2 p, incident L P ∧ incident L Q := by
  let w := cross3 P.vec Q.vec
  have hw : w ≠ 0 := by
    intro hz
    have h0 : P.vec 1 * Q.vec 2 = P.vec 2 * Q.vec 1 := sub_eq_zero.mp (congrFun hz 0)
    have h1 : P.vec 2 * Q.vec 0 = P.vec 0 * Q.vec 2 := sub_eq_zero.mp (congrFun hz 1)
    have h2 : P.vec 0 * Q.vec 1 = P.vec 1 * Q.vec 0 := sub_eq_zero.mp (congrFun hz 2)
    apply hPQ
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, P.vec i ≠ 0 := by
      by_contra h; push Not at h; exact vec_ne_zero P (funext h)
    have hprop : Q.vec = (Q.vec i * (P.vec i)⁻¹) • P.vec := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hi
      have hcancel : Q.vec i * (P.vec i)⁻¹ * P.vec j * P.vec i = Q.vec i * P.vec j := by
        calc Q.vec i * (P.vec i)⁻¹ * P.vec j * P.vec i
            = Q.vec i * ((P.vec i)⁻¹ * P.vec i) * P.vec j := by ring
          _ = Q.vec i * 1 * P.vec j := by rw [inv_mul_cancel₀ hi]
          _ = Q.vec i * P.vec j := by ring
      rw [hcancel]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination h2
      · linear_combination -h1
      · linear_combination -h2
      · linear_combination h0
      · linear_combination h1
      · linear_combination -h0
    have hc : Q.vec i * (P.vec i)⁻¹ ≠ 0 := by
      intro h0'
      apply vec_ne_zero Q
      rw [hprop, h0', zero_smul]
    exact (eq_of_smul_vec_eq hc hprop.symm).1
  refine ⟨ofVec w, ?_, ?_⟩
  · have hlead := leadScalar_ne_zero hw
    have hsm := leadScalar_smul_ofVec hw
    constructor
    · unfold incident
      have : leadScalar w * dot3 (ofVec w).vec P.vec = 0 := by
        rw [← dot3_smul_left, hsm]; exact dot3_cross3_left P.vec Q.vec
      exact (mul_eq_zero.mp this).resolve_left hlead
    · unfold incident
      have : leadScalar w * dot3 (ofVec w).vec Q.vec = 0 := by
        rw [← dot3_smul_left, hsm]; exact dot3_cross3_right P.vec Q.vec
      exact (mul_eq_zero.mp this).resolve_left hlead
  · rintro L ⟨hLP, hLQ⟩
    -- Uniqueness: in chart of P, L is determined by localSlope P L, which must be orthogonal to (y1·Q, y2·Q) ≠ 0
    have hQ_s : dot3 (fun i => ((chart P).y1 i : ZMod p)) Q.vec ≠ 0 ∨
        dot3 (fun i => ((chart P).y2 i : ZMod p)) Q.vec ≠ 0 := by
      by_contra h
      push Not at h
      -- Then Q.vec = (y0·Q) • P.vec, contradicting P ≠ Q!
      have hQrec : Q.vec = dot3 (fun i => ((chart P).y0 i : ZMod p)) Q.vec • P.vec := by
        let qint : Fin 3 → ℤ := Q.intVec
        have hr := congrArg (fun u : Fin 3 → ℤ => (fun i => (u i : ZMod p))) ((chart P).reconstruct qint)
        funext i
        have hri := congrFun hr i
        simp only [qint, intVec_cast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
          Int.cast_mul] at hri
        have hdot_c (y : Fin 3 → ℤ) : ((dot3 y Q.intVec : ℤ) : ZMod p) =
            dot3 (fun j => (y j : ZMod p)) Q.vec := by
          have := (dot3_map (Int.castRingHom (ZMod p)) y Q.intVec).symm
          simpa only [Int.coe_castRingHom, intVec_cast] using this
        rw [hdot_c, hdot_c, hdot_c, h.1, h.2] at hri
        simpa using hri
      have hnz : dot3 (fun i => ((chart P).y0 i : ZMod p)) Q.vec ≠ 0 := by
        intro hz; apply vec_ne_zero Q; rw [hQrec, hz, zero_smul]
      exact hPQ (eq_of_smul_vec_eq hnz hQrec.symm).1
    -- Both L and ofVec w lie in the 1D kernel of (s1, s2) ↦ s1 * q1 + s2 * q2!
    let q1 := dot3 (fun i => ((chart P).y1 i : ZMod p)) Q.vec
    let q2 := dot3 (fun i => ((chart P).y2 i : ZMod p)) Q.vec
    have orth (M : P2 p) (hMP : incident M P) (hMQ : incident M Q) :
        (localSlope P M).1 * q1 + (localSlope P M).2 * q2 = 0 := by
      have hMvec : M.vec = slopeVec P (localSlope P M).1 (localSlope P M).2 := by
        have hr := dual_reconstruct_zmod P M.vec
        rw [hMP] at hr
        funext i
        have hri := congrFun hr i
        simpa [slopeVec, localSlope] using hri
      have h0 : dot3 (slopeVec P (localSlope P M).1 (localSlope P M).2) Q.vec = 0 := by
        rw [← hMvec]; exact hMQ
      change dot3 ((localSlope P M).1 • (fun i => ((chart P).y1 i : ZMod p)) +
          (localSlope P M).2 • (fun i => ((chart P).y2 i : ZMod p))) Q.vec = 0 at h0
      rw [dot3_add_left, dot3_smul_left, dot3_smul_left] at h0
      exact h0
    have hM1 := orth L hLP hLQ
    have hM2 : (localSlope P (ofVec w)).1 * q1 + (localSlope P (ofVec w)).2 * q2 = 0 := by
      have hlead := leadScalar_ne_zero hw
      have hsm := leadScalar_smul_ofVec hw
      apply orth (ofVec w)
      · unfold incident
        have : leadScalar w * dot3 (ofVec w).vec P.vec = 0 := by
          rw [← dot3_smul_left, hsm]; exact dot3_cross3_left P.vec Q.vec
        exact (mul_eq_zero.mp this).resolve_left hlead
      · unfold incident
        have : leadScalar w * dot3 (ofVec w).vec Q.vec = 0 := by
          rw [← dot3_smul_left, hsm]; exact dot3_cross3_right P.vec Q.vec
        exact (mul_eq_zero.mp this).resolve_left hlead
    -- Both L and ofVec w have slopes orthogonal to (q1, q2) ≠ 0, so proportional slopes, hence equal lines!
    obtain ⟨k1, hk1⟩ := (linesThroughEquiv P).surjective ⟨L, hLP⟩
    have hwP : incident (ofVec w) P := by
      unfold incident
      have hlead := leadScalar_ne_zero hw
      have hsm := leadScalar_smul_ofVec hw
      have : leadScalar w * dot3 (ofVec w).vec P.vec = 0 := by
        rw [← dot3_smul_left, hsm]; exact dot3_cross3_left P.vec Q.vec
      exact (mul_eq_zero.mp this).resolve_left hlead
    obtain ⟨k2, hk2⟩ := (linesThroughEquiv P).surjective ⟨ofVec w, hwP⟩
    have hL_eq : L = lineOfSlope P k1 := (congrArg Subtype.val hk1).symm
    have hw_eq : ofVec w = lineOfSlope P k2 := (congrArg Subtype.val hk2).symm
    rw [hL_eq] at hM1; rw [hw_eq] at hM2
    rw [localSlope_lineOfSlope] at hM1 hM2
    have h1' : (canonSlope k1).1 * q1 + (canonSlope k1).2 * q2 = 0 := by
      have : lineOfSlopeScalar P k1 * ((canonSlope k1).1 * q1 + (canonSlope k1).2 * q2) = 0 := by
        linear_combination hM1
      exact (mul_eq_zero.mp this).resolve_left (lineOfSlopeScalar_ne_zero P k1)
    have h2' : (canonSlope k2).1 * q1 + (canonSlope k2).2 * q2 = 0 := by
      have : lineOfSlopeScalar P k2 * ((canonSlope k2).1 * q1 + (canonSlope k2).2 * q2) = 0 := by
        linear_combination hM2
      exact (mul_eq_zero.mp this).resolve_left (lineOfSlopeScalar_ne_zero P k2)
    have hk : k1 = k2 := by
      cases k1 with
      | none =>
        cases k2 with
        | none => rfl
        | some t =>
          simp [canonSlope] at h1' h2'
          rw [h1', mul_zero, zero_add] at h2'
          rcases hQ_s with hq1 | hq2
          · exact absurd h1' hq1
          · exact absurd h2' hq2
      | some t1 =>
        cases k2 with
        | none =>
          simp [canonSlope] at h1' h2'
          rw [h2', mul_zero, zero_add] at h1'
          rcases hQ_s with hq1 | hq2
          · exact absurd h2' hq1
          · exact absurd h1' hq2
        | some t2 =>
          simp [canonSlope] at h1' h2'
          have hq1 : q1 ≠ 0 := by
            intro hq1z; rw [hq1z, mul_zero, zero_add] at h1'
            rcases hQ_s with hq1' | hq2'
            · exact absurd hq1z hq1'
            · exact absurd h1' hq2'
          have hdiff : (t1 - t2) * q1 = 0 := by linear_combination h1' - h2'
          exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hq1))
    rw [hL_eq, hw_eq, hk]

/-- Dual version: two distinct lines intersect at a unique point. -/
lemma exists_unique_intersection [Fact p.Prime] {L₁ L₂ : P2 p} (hL : L₁ ≠ L₂) :
    ∃! P : P2 p, incident L₁ P ∧ incident L₂ P := by
  simpa only [incident_comm] using exists_unique_joining_line hL

/-- For distinct points `Q ≠ P`, there exists a line through `Q` avoiding `P`. -/
lemma exists_line_through_avoiding [Fact p.Prime] {Q P : P2 p} (hQP : Q ≠ P) :
    ∃ N : P2 p, incident N Q ∧ ¬ incident N P := by
  obtain ⟨L_QP, ⟨hL1, hL2⟩, huniq⟩ := exists_unique_joining_line hQP
  have hcard : 1 < (linesThrough Q).card := by
    rw [card_linesThrough]; have := Fact.out (p := p.Prime).two_le; omega
  obtain ⟨N, hNQ, hN_ne⟩ := Finset.exists_mem_ne hcard L_QP
  refine ⟨N, (Finset.mem_filter.mp hNQ).2, ?_⟩
  intro hNP
  exact hN_ne (huniq N ⟨(Finset.mem_filter.mp hNQ).2, hNP⟩)

/-- For any incidence `(L, P)`, there exists another line `M ≠ L` through `P`. -/
lemma exists_other_line_through [Fact p.Prime] (L P : P2 p) :
    ∃ M : P2 p, incident M P ∧ M ≠ L := by
  have hcard : 1 < (linesThrough P).card := by
    rw [card_linesThrough]; have := Fact.out (p := p.Prime).two_le; omega
  obtain ⟨M, hMP, hML⟩ := Finset.exists_mem_ne hcard L
  exact ⟨M, (Finset.mem_filter.mp hMP).2, hML⟩

/-- **Singer-cycle matching partition of `PG(2, p)`**:
for every prime `p`, the `(p + 1)(p² + p + 1)` point–line incidences partition into `p + 1`
edge-disjoint perfect matchings `π : Option (ZMod p) → Equiv.Perm (P2 p)`. -/
theorem exists_matching_partition [hp : Fact p.Prime] :
    ∃ π : Option (ZMod p) → Equiv.Perm (P2 p),
      (∀ t L, incident L (π t L)) ∧
      (∀ L P, incident L P → ∃! t, π t L = P) := by
  -- Use K = GaloisField p 3, a 3-dimensional ZMod p-vector space and a field!
  let K := GaloisField p 3
  have hnatCardK : Nat.card K = p ^ 3 := GaloisField.card p 3 (by decide)
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hnatCardK]; exact pow_ne_zero 3 hp.out.ne_zero)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact hnatCardK
  have hfinrank : Module.finrank (ZMod p) K = 3 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hcardK] at hpow
    exact Nat.pow_right_injective hp.out.two_le hpow.symm
  -- Linear equivalence e : K ≃ₗ[ZMod p] (Fin 3 → ZMod p)
  have hdim3 : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by
    simp
  let e : K ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
    LinearEquiv.ofFinrankEq K (Fin 3 → ZMod p) (hfinrank.trans hdim3.symm)
  -- Pick the nonzero linear functional φ(x) := (e x) 0 : K →ₗ[ZMod p] ZMod p
  let φ : K →ₗ[ZMod p] ZMod p := (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin 3 => ZMod p) 0).comp e.toLinearMap
  have hφ_surj : Function.Surjective φ := by
    intro c
    refine ⟨e.symm ![c, 0, 0], ?_⟩
    simp [φ]
  -- Nondegenerate symmetric bilinear pairing B(u, v) := φ (u * v) gives a linear equivalence
  -- ψ : K ≃ₗ[ZMod p] (Fin 3 → ZMod p) such that dot3 (ψ u) (e v) = φ (u * v)!
  let ψMap : K →ₗ[ZMod p] (Fin 3 → ZMod p) :=
    { toFun := fun u i => φ (u * e.symm (Pi.single i 1))
      map_add' := fun u₁ u₂ => by funext i; simp [add_mul, map_add]
      map_smul' := fun c u => by funext i; simp [map_smul] }
  have hdot_ψ (u v : K) : dot3 (ψMap u) (e v) = φ (u * v) := by
    have hv : v = ∑ i : Fin 3, (e v i) • e.symm (Pi.single i 1) := by
      apply e.injective
      rw [map_sum]
      funext j
      simp only [Finset.sum_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_three]
      fin_cases j <;> simp
    conv_rhs => rw [hv]
    rw [Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, smul_eq_mul, Fin.sum_univ_three, dot3, ψMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hψ_inj : Function.Injective ψMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    obtain ⟨w, hw⟩ := hφ_surj 1
    have h1 := hdot_ψ u (u⁻¹ * w)
    rw [hu, mul_inv_cancel_left₀ hu0, hw] at h1
    simp [dot3] at h1
  let ψ : K ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
    LinearEquiv.ofBijective ψMap
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hfinrank.trans hdim3.symm)).mp hψ_inj |> fun hsur => ⟨hψ_inj, hsur⟩)
  -- Projective representatives of the p + 1 nonzero lines in ker φ:
  -- since φ(x) = (e x) 0, ker φ = {x | (e x) 0 = 0}, parameterized by Option (ZMod p) via
  -- δ(none) = e.symm ![0, 1, 0], δ(some t) = e.symm ![0, t, 1]!
  let δ : Option (ZMod p) → K := fun k =>
    e.symm ![0, (canonSlope k).1, (canonSlope k).2]
  have hδ_ker (k : Option (ZMod p)) : φ (δ k) = 0 := by
    simp [φ, δ]
  have hδ_ne (k : Option (ZMod p)) : δ k ≠ 0 := by
    intro h
    have h' := congrArg e h
    simp only [δ, LinearEquiv.apply_symm_apply, map_zero] at h'
    rcases canonSlope_ne_zero k with h1 | h2
    · exact h1 (congrFun h' 1)
    · exact h2 (congrFun h' 2)
  -- Every nonzero x in ker φ is uniquely c • δ k for some k and c ≠ 0!
  have hker_rep : ∀ x : K, x ≠ 0 → φ x = 0 →
      ∃! k : Option (ZMod p), ∃ c : ZMod p, c ≠ 0 ∧ x = c • δ k := by
    intro x hx hφx
    have hx0 : e x 0 = 0 := hφx
    have hx12 : e x 1 ≠ 0 ∨ e x 2 ≠ 0 := by
      by_contra h; push Not at h
      apply hx; apply e.injective; rw [map_zero]
      funext i; fin_cases i <;> simp [hx0, h.1, h.2]
    have hex : ∃ k : Option (ZMod p), ∃ c : ZMod p, c ≠ 0 ∧ x = c • δ k := by
      by_cases h2 : e x 2 = 0
      · have h1 : e x 1 ≠ 0 := hx12.resolve_right (not_not.mpr h2)
        refine ⟨none, e x 1, h1, ?_⟩
        apply e.injective
        simp only [δ, canonSlope, map_smul, LinearEquiv.apply_symm_apply]
        funext i; fin_cases i <;> simp [hx0, h2]
      · refine ⟨some ((e x 2)⁻¹ * e x 1), e x 2, h2, ?_⟩
        apply e.injective
        simp only [δ, canonSlope, map_smul, LinearEquiv.apply_symm_apply]
        funext i; fin_cases i <;> simp [hx0, mul_inv_cancel_left₀ h2]
    obtain ⟨k, c, hc, hxk⟩ := hex
    refine ⟨k, ⟨c, hc, hxk⟩, ?_⟩
    rintro k' ⟨c', hc', hxk'⟩
    have heq := congrArg e (hxk'.symm.trans hxk)
    simp only [δ, map_smul, LinearEquiv.apply_symm_apply] at heq
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    cases k' with
    | none =>
      cases k with
      | none => rfl
      | some t => simp [canonSlope] at h2; exact absurd h2.symm hc
    | some t' =>
      cases k with
      | none => simp [canonSlope] at h2; exact absurd h2 hc'
      | some t =>
        simp [canonSlope] at h1 h2
        rw [h2] at h1
        exact congrArg some (mul_left_cancel₀ hc h1)
  -- For each k : Option (ZMod p), define the permutation π k on P2 p by:
  -- L ↦ ofVec (e ((ψ.symm L.vec)⁻¹ * δ k))!
  let πFun : Option (ZMod p) → P2 p → P2 p := fun k L =>
    ofVec (e ((ψ.symm L.vec)⁻¹ * δ k))
  let πInv : Option (ZMod p) → P2 p → P2 p := fun k P =>
    ofVec (ψ ((e.symm P.vec)⁻¹ * δ k))
  have hψ_symm_ne (L : P2 p) : ψ.symm L.vec ≠ 0 := by
    intro h; exact vec_ne_zero L (by simpa using congrArg ψ h)
  have he_symm_ne (P : P2 p) : e.symm P.vec ≠ 0 := by
    intro h; exact vec_ne_zero P (by simpa using congrArg e h)
  have hleft (k : Option (ZMod p)) (L : P2 p) : πInv k (πFun k L) = L := by
    let u := ψ.symm L.vec
    have hu : u ≠ 0 := hψ_symm_ne L
    let v := u⁻¹ * δ k
    have hv : v ≠ 0 := mul_ne_zero (inv_ne_zero hu) (hδ_ne k)
    have hev : e v ≠ 0 := by intro h; exact hv (e.injective (h.trans (map_zero e).symm))
    let c := leadScalar (e v)
    have hc : c ≠ 0 := leadScalar_ne_zero hev
    have hsm : e.symm (πFun k L).vec = c⁻¹ • v := by
      apply e.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, ← leadScalar_smul_ofVec hev,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    -- Now (e.symm (πFun k L).vec)⁻¹ * δ k = (c⁻¹ • (u⁻¹ * δ k))⁻¹ * δ k = c • u!
    have hcalc : (e.symm (πFun k L).vec)⁻¹ * δ k = c • u := by
      rw [hsm, Algebra.smul_def, mul_inv, map_inv₀, inv_inv, mul_assoc, ← Algebra.smul_def]
      congr 1
      simp only [v, mul_inv, inv_inv]
      rw [mul_assoc, inv_mul_cancel₀ (hδ_ne k), mul_one]
    change ofVec (ψ ((e.symm (πFun k L).vec)⁻¹ * δ k)) = L
    rw [hcalc, map_smul]
    have hψu : ψ u = L.vec := ψ.apply_symm_apply L.vec
    rw [hψu, ofVec_smul hc (vec_ne_zero L), ofVec_vec]
  have hright (k : Option (ZMod p)) (P : P2 p) : πFun k (πInv k P) = P := by
    let v := e.symm P.vec
    have hv : v ≠ 0 := he_symm_ne P
    let u := v⁻¹ * δ k
    have hu : u ≠ 0 := mul_ne_zero (inv_ne_zero hv) (hδ_ne k)
    have hψu : ψ u ≠ 0 := by intro h; exact hu (ψ.injective (h.trans (map_zero ψ).symm))
    let c := leadScalar (ψ u)
    have hc : c ≠ 0 := leadScalar_ne_zero hψu
    have hsm : ψ.symm (πInv k P).vec = c⁻¹ • u := by
      apply ψ.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, ← leadScalar_smul_ofVec hψu,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hcalc : (ψ.symm (πInv k P).vec)⁻¹ * δ k = c • v := by
      rw [hsm, Algebra.smul_def, mul_inv, map_inv₀, inv_inv, mul_assoc, ← Algebra.smul_def]
      congr 1
      simp only [u, mul_inv, inv_inv]
      rw [mul_assoc, inv_mul_cancel₀ (hδ_ne k), mul_one]
    change ofVec (e ((ψ.symm (πInv k P).vec)⁻¹ * δ k)) = P
    rw [hcalc, map_smul]
    have hev : e v = P.vec := e.apply_symm_apply P.vec
    rw [hev, ofVec_smul hc (vec_ne_zero P), ofVec_vec]
  let π : Option (ZMod p) → Equiv.Perm (P2 p) := fun k =>
    ⟨πFun k, πInv k, hleft k, hright k⟩
  refine ⟨π, ?_, ?_⟩
  · intro k L
    unfold incident
    let u := ψ.symm L.vec
    let v := u⁻¹ * δ k
    have hu : u ≠ 0 := hψ_symm_ne L
    have hv : v ≠ 0 := mul_ne_zero (inv_ne_zero hu) (hδ_ne k)
    have hev : e v ≠ 0 := by intro h; exact hv (e.injective (h.trans (map_zero e).symm))
    have h1 : leadScalar (e v) * dot3 L.vec (π k L).vec = 0 := by
      rw [← dot3_smul_right]
      change dot3 L.vec (leadScalar (e v) • (ofVec (e v)).vec) = 0
      rw [leadScalar_smul_ofVec hev, ← ψ.apply_symm_apply L.vec]
      change dot3 (ψMap u) (e v) = 0
      rw [hdot_ψ, mul_inv_cancel_left₀ hu, hδ_ker k]
    exact (mul_eq_zero.mp h1).resolve_left (leadScalar_ne_zero hev)
  · intro L P hLP
    let u := ψ.symm L.vec
    let v := e.symm P.vec
    have hu : u ≠ 0 := hψ_symm_ne L
    have hv : v ≠ 0 := he_symm_ne P
    have huv_ne : u * v ≠ 0 := mul_ne_zero hu hv
    have huv_ker : φ (u * v) = 0 := by
      rw [← hdot_ψ]
      change dot3 (ψ (ψ.symm L.vec)) (e (e.symm P.vec)) = 0
      rw [ψ.apply_symm_apply, e.apply_symm_apply]
      exact hLP
    obtain ⟨k, ⟨c, hc, hck⟩, huniq⟩ := hker_rep (u * v) huv_ne huv_ker
    refine ⟨k, ?_, ?_⟩
    · change ofVec (e (u⁻¹ * δ k)) = P
      have hcalc : u⁻¹ * δ k = c⁻¹ • v := by
        have h1 : δ k = c⁻¹ • (u * v) := by
          rw [hck, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [h1, mul_smul_comm, inv_mul_cancel_left₀ hu]
      rw [hcalc, map_smul, e.apply_symm_apply, ofVec_smul (inv_ne_zero hc) (vec_ne_zero P), ofVec_vec]
    · intro k' hk'
      change ofVec (e (u⁻¹ * δ k')) = P at hk'
      let w := u⁻¹ * δ k'
      have hw : w ≠ 0 := mul_ne_zero (inv_ne_zero hu) (hδ_ne k')
      have hew : e w ≠ 0 := by intro h; exact hw (e.injective (h.trans (map_zero e).symm))
      let s := leadScalar (e w)
      have hs : s ≠ 0 := leadScalar_ne_zero hew
      have hsw : s • P.vec = e w := by
        rw [← hk']; exact leadScalar_smul_ofVec hew
      have hv_eq : s • v = w := by
        apply e.injective
        rw [map_smul, e.apply_symm_apply, hsw]
      have huv_eq : u * v = s⁻¹ • δ k' := by
        have : s • (u * v) = δ k' := by
          rw [← mul_smul_comm, hv_eq]; exact mul_inv_cancel_left₀ hu _
        rw [← this, smul_smul, inv_mul_cancel₀ hs, one_smul]
      exact huniq k' ⟨s⁻¹, inv_ne_zero hs, huv_eq⟩

end P2

end MathDiscovery.SchinzelAllPrime
