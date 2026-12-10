import Exploration.SolOvernightFanoBalanced
import Exploration.SolOvernightFanoSparse

namespace SolOvernightFano

open Finset

noncomputable section

structure GroupedFactors (normal : Fin 14 → IntegerVector) where
  index : BinaryVector → Fin 2 → Fin 14
  different : ∀ a, a≠0 → index a 0≠index a 1
  class_eq : ∀ a, a≠0 → ∀ i, reduceVector (normal (index a i))=a
  covers : ∀ a, a≠0 → ∀ j, reduceVector (normal j)=a → ∃ i, index a i=j

theorem groupedFactors_exists (normal : Fin 14 → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x) :
    Nonempty (GroupedFactors normal) := by
  classical
  have h : ∀ a : BinaryVector, ∃ i j : Fin 14, a≠0 →
      i≠j ∧ (univ.filter (fun k ↦ reduceVector (normal k)=a))={i,j} := by
    intro a
    by_cases ha : a=0
    · exact ⟨0,0,fun h ↦ (h ha).elim⟩
    · obtain ⟨i,j,hi,hj⟩ := card_eq_two.1 (two_factors_per_class normal hn hf a ha)
      exact ⟨i,j,fun _ ↦ ⟨hi,hj⟩⟩
  choose i j hij using h
  let idx (a : BinaryVector) (k : Fin 2) := if k=0 then i a else j a
  refine ⟨⟨idx,?_,?_,?_⟩⟩
  · intro a ha
    simpa [idx] using (hij a ha).1
  · intro a ha k
    have hm : idx a k ∈ ({i a,j a}:Finset (Fin 14)) := by
      by_cases hk : k=0 <;> simp [idx,hk]
    rw [← (hij a ha).2] at hm
    exact (mem_filter.1 hm).2
  · intro a ha t ht
    have hm : t ∈ ({i a,j a}:Finset (Fin 14)) := by
      rw [← (hij a ha).2]
      exact mem_filter.2 ⟨mem_univ _,ht⟩
    rcases (by simpa only [mem_insert,mem_singleton] using hm : t=i a ∨ t=j a) with he | he
    · exact ⟨0,by simpa [idx] using he.symm⟩
    · exact ⟨1,by simpa [idx] using he.symm⟩

theorem GroupedFactors.index_injective {normal : Fin 14 → IntegerVector}
    (g : GroupedFactors normal) {a : BinaryVector} (ha : a≠0) :
    Function.Injective (g.index a) := by
  intro i j he
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact False.elim (g.different a ha he) | exact False.elim (g.different a ha he.symm)

def offsets (normal : Fin 14 → IntegerVector) (g : GroupedFactors normal)
    (a x : BinaryVector) (i : Fin 2) : ZMod 2 :=
  -((zDot (normal (g.index a i)) (liftVector x) / 2 : ℤ) : ZMod 2)

def tied (normal : Fin 14 → IntegerVector) (g : GroupedFactors normal)
    (a x : BinaryVector) : Prop :=
  offsets normal g a x 0=offsets normal g a x 1

theorem hit_pair_iff (normal : Fin 14 → IntegerVector)
    (g : GroupedFactors normal) {a x : BinaryVector} (ha : a≠0)
    (hax : zDot a x=0) (i : Fin 2) (y : BinaryVector) :
    g.index a i∈hitSet normal (refineVector (liftVector x) 1 y) 2 ↔
      zDot a y=offsets normal g a x i := by
  have h1 : g.index a i∈hitSet normal (liftVector x) 1 := by
    rw [hitSet_first_eq,mem_filter,g.class_eq a ha i,hax]
    simp
  have h := mem_hitSet.1 h1
  rw [mem_hitSet]
  simpa only [next_dvd_iff h y,g.class_eq a ha i,offsets,pow_one]

end

end SolOvernightFano
