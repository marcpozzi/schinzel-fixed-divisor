import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pi

namespace SolOvernightFano

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Finset

abbrev BinaryVector := Fin 3 → ZMod 2

def zDot {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  a 0*b 0+a 1*b 1+a 2*b 2

def points : Finset BinaryVector := univ.erase 0

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem points_card : points.card=7 := by decide

theorem dot_one_fiber (a : BinaryVector) (ha : a≠0) (b : ZMod 2) :
    (univ.filter fun x : BinaryVector ↦ zDot a x=b).card=4 := by
  exact (by decide : ∀ a : BinaryVector, a≠0 → ∀ b : ZMod 2,
    (univ.filter fun x : BinaryVector ↦ zDot a x=b).card=4) a ha b

theorem same_line_fiber (a : BinaryVector) (ha : a≠0) :
    (points.filter fun x ↦ zDot a x=0).card=3 := by
  exact (by decide : ∀ a : BinaryVector, a≠0 →
    (points.filter fun x ↦ zDot a x=0).card=3) a ha

theorem distinct_line_fiber (a b : BinaryVector) (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    (points.filter fun x ↦ zDot a x=0 ∧ zDot b x=0).card=1 := by
  exact (by decide : ∀ a b : BinaryVector, a≠0 → b≠0 → a≠b →
    (points.filter fun x ↦ zDot a x=0 ∧ zDot b x=0).card=1) a b ha hb hab

theorem exists_dot_pair_eq (a b : BinaryVector) (ha : a≠0) (hb : b≠0) (hab : a≠b)
    (u v : ZMod 2) :
    ∃ x : BinaryVector, zDot a x=u ∧ zDot b x=v := by
  have h := (by decide : ∀ a b : BinaryVector, a≠0 → b≠0 → a≠b → ∀ u v : ZMod 2,
    (univ.filter fun x : BinaryVector ↦ zDot a x=u ∧ zDot b x=v).Nonempty) a b ha hb hab u v
  obtain ⟨x,hx⟩ := h
  exact ⟨x,(mem_filter.1 hx).2⟩

theorem exists_line_point_zero_of_diff (a b : BinaryVector) (ha : a≠0)
    (h : ∀ p∈points, zDot a p=0 → zDot b p≠0) : False := by
  exact (by decide : ∀ a b : BinaryVector, a≠0 →
    (∀ p∈points, zDot a p=0 → zDot b p≠0) → False) a b ha h

theorem point_line_three_sum (x a b c : BinaryVector) (hx : x≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hax : zDot a x=0) (hbx : zDot b x=0) (hcx : zDot c x=0) :
    c=a+b := by
  funext i
  exact (by decide : ∀ (x a b c : BinaryVector), x≠0 → a≠0 → b≠0 → c≠0 →
    a≠b → a≠c → b≠c → zDot a x=0 → zDot b x=0 → zDot c x=0 →
    ∀ i : Fin 3, c i=a i+b i) x a b c hx ha hb hc hab hac hbc hax hbx hcx i

def liftSlope (plane : Fin 3) (v : Fin 2 → Bool) : Bool :=
  if plane=0 then v 0 else if plane=1 then v 1 else xor (v 0) (v 1)

def liftHits (tied bias : Fin 3 → Bool) (v : Fin 2 → Bool) (i : Fin 3) : ℕ :=
  if tied i then if liftSlope i v=bias i then 2 else 0 else 1

def viableTies (tied bias : Fin 3 → Bool) : Prop :=
  ∀ v : Fin 2 → Bool, (∑ i : Fin 3,liftHits tied bias v i)≥3 ∨
    ∃ i : Fin 3,liftHits tied bias v i=2

theorem viable_ties_all_or_none (tied bias : Fin 3 → Bool)
    (h : viableTies tied bias) :
    (∀ i,tied i=false) ∨ (∀ i,tied i=true) := by
  exact (by decide : ∀ (tied bias : Fin 3 → Bool),
    (∀ v : Fin 2 → Bool, (∑ i : Fin 3,liftHits tied bias v i)≥3 ∨
      ∃ i : Fin 3,liftHits tied bias v i=2) →
    (∀ i,tied i=false) ∨ (∀ i,tied i=true)) tied bias h

theorem viable_tied_pair_has_sparse_lift (tied bias : Fin 3 → Bool)
    (h : viableTies tied bias) (ht : ∀ i,tied i=true) (i : Fin 3) :
    ∃ v : Fin 2 → Bool, liftHits tied bias v i=2 ∧
      ∀ j, j≠i → liftHits tied bias v j=0 := by
  exact (by decide : ∀ (tied bias : Fin 3 → Bool),
    (∀ v : Fin 2 → Bool, (∑ i : Fin 3,liftHits tied bias v i)≥3 ∨
      ∃ i : Fin 3,liftHits tied bias v i=2) →
    (∀ i,tied i=true) → ∀ i : Fin 3, ∃ v : Fin 2 → Bool,
      liftHits tied bias v i=2 ∧ ∀ j, j≠i → liftHits tied bias v j=0) tied bias h ht i

#print axioms exists_line_point_zero_of_diff
#print axioms viable_ties_all_or_none
#print axioms viable_tied_pair_has_sparse_lift

end SolOvernightFano
