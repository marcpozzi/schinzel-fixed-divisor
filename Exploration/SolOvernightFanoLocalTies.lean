import Exploration.SolOvernightFanoPairCounts

namespace SolOvernightFano

open Finset

noncomputable section

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

def valueBit (a : ZMod 2) : Bool := a==1

theorem valueBit_bitValue (b : Bool) : valueBit (bitValue b)=b := by cases b <;> decide

theorem bitValue_valueBit (a : ZMod 2) : bitValue (valueBit a)=a :=
  (by decide : ∀ a : ZMod 2, bitValue (valueBit a)=a) a

private theorem bitValue_xor (b c : Bool) : bitValue (xor b c)=bitValue b+bitValue c :=
  (by decide : ∀ b c : Bool, bitValue (xor b c)=bitValue b+bitValue c) b c

private theorem dot_add_normal (a b x : BinaryVector) :
    zDot (a+b) x=zDot a x+zDot b x := by
  simp only [zDot,Pi.add_apply]
  ring

def tieShape {normal : Fin 14→IntegerVector} (g : GroupedFactors normal)
    {x : BinaryVector} (L : IncidentClasses x) (i : Fin 3) : Bool :=
  decide (offsets normal g (L.line i) x 0=offsets normal g (L.line i) x 1)

def tieBias {normal : Fin 14→IntegerVector} (g : GroupedFactors normal)
    {x : BinaryVector} (L : IncidentClasses x) (i : Fin 3) : Bool :=
  valueBit (offsets normal g (L.line i) x 0)

theorem exists_direction_for_local_bits {x : BinaryVector} (hx : x≠0)
    (L : IncidentClasses x) (v : Fin 2→Bool) :
    ∃ y : BinaryVector, ∀ i : Fin 3,zDot (L.line i) y=bitValue (liftSlope i v) := by
  have h01 : L.line 0≠L.line 1 := fun h ↦ (by decide : (0:Fin 3)≠1) (L.injective h)
  have h02 : L.line 0≠L.line 2 := fun h ↦ (by decide : (0:Fin 3)≠2) (L.injective h)
  have h12 : L.line 1≠L.line 2 := fun h ↦ (by decide : (1:Fin 3)≠2) (L.injective h)
  obtain ⟨y,h0,h1⟩ := exists_dot_pair_eq (L.line 0) (L.line 1)
    (L.nonzero 0) (L.nonzero 1) h01 (bitValue (v 0)) (bitValue (v 1))
  have h2 := point_line_three_sum x (L.line 0) (L.line 1) (L.line 2)
    hx (L.nonzero 0) (L.nonzero 1) (L.nonzero 2) h01 h02 h12
    (L.ortho 0) (L.ortho 1) (L.ortho 2)
  refine ⟨y,?_⟩
  intro i
  fin_cases i
  · simpa [liftSlope] using h0
  · simpa [liftSlope] using h1
  · change zDot (L.line 2) y=bitValue (xor (v 0) (v 1))
    rw [h2,dot_add_normal,h0,h1,bitValue_xor]

private theorem local_pairHits_eq {normal : Fin 14→IntegerVector} (g : GroupedFactors normal)
    {x : BinaryVector} (L : IncidentClasses x) {y : BinaryVector} {v : Fin 2→Bool}
    (hy : ∀ i,zDot (L.line i) y=bitValue (liftSlope i v)) (i : Fin 3) :
    pairHits normal g (L.line i) x y=liftHits (tieShape g L) (tieBias g L) v i := by
  have auxiliary (a b : ZMod 2) (flag : Bool) :
      (if bitValue flag=a then 1 else 0)+(if bitValue flag=b then 1 else 0) =
        if decide (a=b) then if flag=valueBit a then 2 else 0 else 1 :=
    (by decide : ∀ (a b : ZMod 2) (flag : Bool),
      (if bitValue flag=a then 1 else 0)+(if bitValue flag=b then 1 else 0) =
        if decide (a=b) then if flag=valueBit a then 2 else 0 else 1) a b flag
  simp only [pairHits,liftHits,tieShape,tieBias,hy]
  convert auxiliary (offsets normal g (L.line i) x 0) (offsets normal g (L.line i) x 1)
    (liftSlope i v) using 1 <;> congr <;> exact Subsingleton.elim _ _

private theorem incident_of_refined_hit (normal : Fin 14→IntegerVector)
    {x y : BinaryVector} {i : Fin 14}
    (hi : i∈hitSet normal (refineVector (liftVector x) 1 y) 2) :
    zDot (reduceVector (normal i)) x=0 := by
  have h1 : i∈hitSet normal (liftVector x) 1 := by
    rw [mem_hitSet] at hi ⊢
    exact (dvd_dot_refine_iff (by decide : 1≤1) y).1
      ((pow_dvd_pow (2:ℤ) (by decide : 1≤2)).trans hi)
  rw [hitSet_first_eq,mem_filter] at h1
  exact h1.2

theorem local_ties_viable (normal : Fin 14→IntegerVector) (g : GroupedFactors normal)
    (hn : ∀ i,reduceVector (normal i)≠0)
    (hf : ∀ x,(512:ℤ)∣productOfLinearForms normal x)
    {x : BinaryVector} (hx : x≠0) (L : IncidentClasses x)
    (h6 : (hitSet normal (liftVector x) 1).card=6) :
    viableTies (tieShape g L) (tieBias g L) := by
  classical
  intro v
  obtain ⟨y,hy⟩ := exists_direction_for_local_bits hx L v
  let A := refineVector (liftVector x) 1 y
  have h6' : (hitSet normal A 1).card=6 := by
    dsimp only [A]
    rw [hitSet_refine_eq _ _ (le_rfl : 1≤1),h6]
  have hcard : (hitSet normal A 2).card=∑ i : Fin 3,liftHits (tieShape g L) (tieBias g L) v i := by
    rw [hitSet_card_eq_pairHits normal hn g L y]
    exact sum_congr rfl fun i _ ↦ local_pairHits_eq g L hy i
  rw [← hcard]
  by_cases h3 : 3≤(hitSet normal A 2).card
  · exact Or.inl h3
  · right
    have h2 := hit_two_at_least_two normal hn hf A h6'
    have h2' : (hitSet normal A 2).card=2 := by omega
    obtain ⟨i,j,hij,hs⟩ := card_eq_two.1 h2'
    have hi : i∈hitSet normal A 2 := by simp [hs]
    have hj : j∈hitSet normal A 2 := by simp [hs]
    have hclass := two_hits_share_class normal hn hf A h6' hij h2' hi hj
    obtain ⟨k,hk⟩ := L.covers _ (hn i) (incident_of_refined_hit normal hi)
    obtain ⟨a,ha⟩ := g.covers _ (L.nonzero k) i hk.symm
    obtain ⟨b,hb⟩ := g.covers _ (L.nonzero k) j (hclass.symm.trans hk.symm)
    have hab : a≠b := fun he ↦ hij (ha.symm.trans (congrArg (g.index (L.line k)) he) |>.trans hb)
    refine ⟨k,?_⟩
    rw [← local_pairHits_eq g L hy k,hit_pair_both_iff normal g (L.nonzero k) (L.ortho k)]
    intro t
    have ht : t=a ∨ t=b := by
      fin_cases t <;> fin_cases a <;> fin_cases b <;> simp_all
    rcases ht with rfl | rfl
    · simpa [ha] using hi
    · simpa [hb] using hj

theorem local_ties_all_or_none (normal : Fin 14→IntegerVector) (g : GroupedFactors normal)
    (hn : ∀ i,reduceVector (normal i)≠0) (hf : ∀ x,(512:ℤ)∣productOfLinearForms normal x)
    {x : BinaryVector} (hx : x≠0) (L : IncidentClasses x)
    (h6 : (hitSet normal (liftVector x) 1).card=6) :
    (∀ a, a≠0 → zDot a x=0 → ¬tied normal g a x) ∨
      (∀ a, a≠0 → zDot a x=0 → tied normal g a x) := by
  classical
  rcases viable_ties_all_or_none _ _ (local_ties_viable normal g hn hf hx L h6) with h | h
  · left
    intro a ha hax
    obtain ⟨i,rfl⟩ := L.covers a ha hax
    simpa [tieShape,tied] using h i
  · right
    intro a ha hax
    obtain ⟨i,rfl⟩ := L.covers a ha hax
    simpa [tieShape,tied] using h i

theorem tied_line_has_sparse_refinement (normal : Fin 14→IntegerVector)
    (g : GroupedFactors normal) (hn : ∀ i,reduceVector (normal i)≠0)
    (hf : ∀ x,(512:ℤ)∣productOfLinearForms normal x)
    {x a : BinaryVector} (hx : x≠0) (ha : a≠0) (hax : zDot a x=0)
    (h6 : (hitSet normal (liftVector x) 1).card=6) (ht : tied normal g a x) :
    ∃ y : BinaryVector, hitSet normal (refineVector (liftVector x) 1 y) 2={g.index a 0,g.index a 1} := by
  classical
  obtain ⟨L⟩ := exists_incidentClasses hx
  have hall := (local_ties_all_or_none normal g hn hf hx L h6).resolve_left (fun h ↦ h a ha hax ht)
  obtain ⟨i,rfl⟩ := L.covers a ha hax
  have hshape (j : Fin 3) : tieShape g L j=true := by
    have hh := hall _ (L.nonzero j) (L.ortho j)
    simpa [tieShape,tied] using hh
  obtain ⟨v,hv,hv'⟩ := viable_tied_pair_has_sparse_lift _ _
    (local_ties_viable normal g hn hf hx L h6) hshape i
  obtain ⟨y,hy⟩ := exists_direction_for_local_bits hx L v
  refine ⟨y,?_⟩
  have hcard : (hitSet normal (refineVector (liftVector x) 1 y) 2).card=2 := by
    rw [hitSet_card_eq_pairHits normal hn g L y,
      sum_congr rfl (fun j _ ↦ local_pairHits_eq g L hy j),
      sum_eq_single i (fun j _ hji ↦ hv' j hji) (by simp),hv]
  have hpair := (hit_pair_both_iff normal g ha hax).1 ((local_pairHits_eq g L hy i).trans hv)
  symm
  apply eq_of_subset_of_card_le
  · simpa [insert_subset_iff] using And.intro (hpair 0) (hpair 1)
  · simp [hcard,g.different _ ha]

end

end SolOvernightFano
