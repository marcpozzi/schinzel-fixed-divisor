import Exploration.SolOvernightFanoPairs
import Mathlib.Data.Fintype.EquivFin

namespace SolOvernightFano

open Finset

noncomputable section

structure IncidentClasses (x : BinaryVector) where
  line : Fin 3 → BinaryVector
  nonzero : ∀ i, line i≠0
  ortho : ∀ i, zDot (line i) x=0
  injective : Function.Injective line
  covers : ∀ a, a≠0 → zDot a x=0 → ∃ i, line i=a

theorem exists_incidentClasses {x : BinaryVector} (hx : x≠0) :
    Nonempty (IncidentClasses x) := by
  classical
  let S := points.filter fun a ↦ zDot a x=0
  have hS : S.card=3 := by
    have he : S=points.filter (fun a ↦ zDot x a=0) := by
      ext a
      simp only [S,mem_filter]
      have hcomm : zDot a x=zDot x a := by unfold zDot; ring
      rw [hcomm]
    rw [he]
    exact same_line_fiber x hx
  let e := (Fintype.equivFinOfCardEq (α := S) (by simpa using hS)).symm
  refine ⟨⟨fun i ↦ (e i).val,?_,?_,?_,?_⟩⟩
  · intro i
    exact mem_points.1 (mem_filter.1 (e i).property).1
  · intro i
    exact (mem_filter.1 (e i).property).2
  · intro i j h
    exact e.injective (Subtype.ext h)
  · intro a ha hax
    let j : S := ⟨a,mem_filter.2 ⟨mem_points.2 ha,hax⟩⟩
    exact ⟨e.symm j,congrArg Subtype.val (e.apply_symm_apply j)⟩

def pairHits (normal : Fin 14 → IntegerVector) (g : GroupedFactors normal)
    (a x y : BinaryVector) : ℕ :=
  (if zDot a y=offsets normal g a x 0 then 1 else 0)
    +(if zDot a y=offsets normal g a x 1 then 1 else 0)

theorem class_index_injective (normal : Fin 14 → IntegerVector)
    (g : GroupedFactors normal) {x : BinaryVector} (L : IncidentClasses x) :
    Function.Injective (fun v : Fin 3×Fin 2 ↦ g.index (L.line v.1) v.2) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  have hclasses := congrArg (fun k ↦ reduceVector (normal k)) h
  simp only [g.class_eq _ (L.nonzero _)] at hclasses
  have hij := L.injective hclasses
  subst j
  exact Prod.ext rfl (g.index_injective (L.nonzero i) h)

theorem hitSet_card_eq_pairHits (normal : Fin 14 → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (g : GroupedFactors normal) {x : BinaryVector} (L : IncidentClasses x) (y : BinaryVector) :
    (hitSet normal (refineVector (liftVector x) 1 y) 2).card=
      ∑ i : Fin 3,pairHits normal g (L.line i) x y := by
  classical
  let S : Finset (Fin 3×Fin 2) := univ.filter fun v ↦
    zDot (L.line v.1) y = offsets normal g (L.line v.1) x v.2
  let idx (v : Fin 3×Fin 2) := g.index (L.line v.1) v.2
  have he : hitSet normal (refineVector (liftVector x) 1 y) 2=S.image idx := by
    ext j
    constructor
    · intro hj
      have h1 : j∈hitSet normal (liftVector x) 1 := by
        rw [mem_hitSet] at hj ⊢
        exact (dvd_dot_refine_iff (by decide : 1≤1) y).1
          ((pow_dvd_pow (2:ℤ) (by decide : 1≤2)).trans hj)
      rw [hitSet_first_eq,mem_filter] at h1
      obtain ⟨i,hi⟩ := L.covers _ (hn j) h1.2
      obtain ⟨k,hk⟩ := g.covers _ (L.nonzero i) j hi.symm
      refine mem_image.2 ⟨(i,k),?_,hk⟩
      apply mem_filter.2
      have hj' : g.index (L.line i) k∈hitSet normal (refineVector (liftVector x) 1 y) 2 := by
        rwa [hk]
      exact ⟨mem_univ _,(hit_pair_iff normal g (L.nonzero i) (L.ortho i) k y).1 hj'⟩
    · rintro hj
      obtain ⟨⟨i,k⟩,hi,rfl⟩ := mem_image.1 hj
      exact (hit_pair_iff normal g (L.nonzero i) (L.ortho i) k y).2 (mem_filter.1 hi).2
  rw [he,card_image_of_injective _ (class_index_injective normal g L)]
  simp only [S,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

theorem hits_at_least_one_of_mem (normal : Fin 14 → IntegerVector)
    (g : GroupedFactors normal) {a x y : BinaryVector} (ha : a≠0)
    (hax : zDot a x=0) {j : Fin 14}
    (hj : j∈hitSet normal (refineVector (liftVector x) 1 y) 2)
    (hc : reduceVector (normal j)=a) :
    1≤pairHits normal g a x y := by
  obtain ⟨i,hi⟩ := g.covers a ha j hc
  have hh := (hit_pair_iff normal g ha hax i y).1 (hi ▸ hj)
  fin_cases i <;> simp [pairHits,hh]

theorem hit_pair_both_iff (normal : Fin 14 → IntegerVector)
    (g : GroupedFactors normal) {a x y : BinaryVector} (ha : a≠0)
    (hax : zDot a x=0) :
    pairHits normal g a x y=2 ↔ ∀ i, g.index a i∈hitSet normal (refineVector (liftVector x) 1 y) 2 := by
  classical
  simp only [pairHits,hit_pair_iff normal g ha hax]
  rw [Fin.forall_fin_two]
  exact (by decide : ∀ z a b : ZMod 2,
    (if z=a then 1 else 0)+(if z=b then 1 else 0)=2 ↔ z=a ∧ z=b)
      (zDot a y) (offsets normal g a x 0) (offsets normal g a x 1)

end

end SolOvernightFano
