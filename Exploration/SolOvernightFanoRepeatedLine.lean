import Exploration.SolOvernightFanoLocalTies
import Exploration.SolOvernightFanoPairDifference

namespace SolOvernightFano

open Finset

noncomputable section

def pairDifference {normal : Fin 14→IntegerVector} (g : GroupedFactors normal)
    (a : BinaryVector) : IntegerVector :=
  normalDifference (normal (g.index a 0)) (normal (g.index a 1)) 1

theorem tied_iff_orthogonal_difference {normal : Fin 14→IntegerVector}
    (g : GroupedFactors normal) {a x : BinaryVector} (ha : a≠0)
    (hax : zDot a x=0) :
    tied normal g a x ↔ zDot (reduceVector (pairDifference g a)) x=0 := by
  have hred : reduceVector (normal (g.index a 0))=reduceVector (normal (g.index a 1)) :=
    (g.class_eq a ha 0).trans (g.class_eq a ha 1).symm
  have hfirst (k : Fin 2) : (2:ℤ)^1∣zDot (normal (g.index a k)) (liftVector x) := by
    rw [← mem_hitSet,hitSet_first_eq,mem_filter,g.class_eq a ha k,hax]
    simp
  have h := same_offset_iff_diff_ortho (diff_dvd_two_of_same_reduce hred) (hfirst 0) (hfirst 1)
  simpa only [tied,offsets,pairDifference,pow_one,reduce_lift] using h

theorem exists_repeated_line (normal : Fin 14→IntegerVector) (g : GroupedFactors normal)
    (hn : ∀ i,reduceVector (normal i)≠0) (hf : ∀ x,(512:ℤ)∣productOfLinearForms normal x) :
    ∃ a∈points, reduceVector (pairDifference g a)=0 ∨ reduceVector (pairDifference g a)=a := by
  classical
  by_contra! hnone
  let relation (a x : BinaryVector) : Prop := zDot a x=0 ∧ tied normal g a x
  let score (P : Prop) [Decidable P] : ℕ := if P then 1 else 0
  have hline (a : BinaryVector) (ha : a∈points) : (∑ x∈points,score (relation a x))=1 := by
    have hnone' := hnone a ha
    have ha' := mem_points.1 ha
    rw [← sum_filter,← card_eq_sum_ones]
    have he : points.filter (relation a) =
        points.filter (fun x ↦ zDot a x=0 ∧ zDot (reduceVector (pairDifference g a)) x=0) := by
      ext x
      by_cases hx : zDot a x=0
      · simp [relation,hx,tied_iff_orthogonal_difference g ha' hx]
      · simp [relation,hx]
    rw [he]
    exact distinct_line_fiber a _ ha' hnone'.1 (Ne.symm hnone'.2)
  have hpoint (x : BinaryVector) (hx : x∈points) :
      (∑ a∈points,score (relation a x))%3=0 := by
    obtain ⟨L⟩ := exists_incidentClasses (mem_points.1 hx)
    have hall := local_ties_all_or_none normal g hn hf (mem_points.1 hx) L
      (first_count_eq_six normal hn hf x (mem_points.1 hx))
    rw [← sum_filter,← card_eq_sum_ones]
    rcases hall with hnone_x | hall_x
    · have he : points.filter (fun a ↦ relation a x)=∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro a ha
        obtain ⟨hm,hor,ht⟩ := mem_filter.1 ha
        exact hnone_x a (mem_points.1 hm) hor ht
      simp [he]
    · have he : points.filter (fun a ↦ relation a x)=points.filter (fun a ↦ zDot x a=0) := by
        ext a
        simp only [mem_filter,relation]
        have hcomm : zDot a x=zDot x a := by unfold zDot; ring
        constructor
        · rintro ⟨ha,hor,_⟩
          exact ⟨ha,hcomm.symm ▸ hor⟩
        · rintro ⟨ha,hor⟩
          have hor' : zDot a x=0 := hcomm.trans hor
          exact ⟨ha,hor',hall_x a (mem_points.1 ha) hor'⟩
      rw [he,same_line_fiber x (mem_points.1 hx)]
  have hsum : (∑ x∈points,∑ a∈points,score (relation a x))=7 := by
    rw [sum_comm,sum_congr rfl (fun a ha ↦ hline a ha),sum_const,points_card,nsmul_eq_mul]
    decide
  have hd : 3∣∑ x∈points,∑ a∈points,score (relation a x) := by
    apply dvd_sum
    intro x hx
    exact Nat.dvd_of_mod_eq_zero (hpoint x hx)
  rw [hsum] at hd
  norm_num at hd

theorem repeated_line_contradiction (normal : Fin 14→IntegerVector) (g : GroupedFactors normal)
    (hn : ∀ i,reduceVector (normal i)≠0) (hf : ∀ x,(512:ℤ)∣productOfLinearForms normal x)
    {a : BinaryVector} (ha : a≠0)
    (hd : reduceVector (pairDifference g a)=0 ∨ reduceVector (pairDifference g a)=a) :
    False := by
  classical
  let A := normal (g.index a 0)
  let B := normal (g.index a 1)
  have hA : reduceVector A=a := g.class_eq a ha 0
  have hB : reduceVector B=a := g.class_eq a ha 1
  have hd' : reduceVector (normalDifference A B 1)=0 ∨
      reduceVector (normalDifference A B 1)=reduceVector B := by simpa [A,B,pairDifference,hB] using hd
  obtain ⟨s,hs,hAB⟩ := can_align_normals_mod_four (hA.trans hB.symm) hd'
  let B' : IntegerVector := fun i ↦ s*B i
  let D := reduceVector (normalDifference A B' 2)
  have hB' : reduceVector B'=a := (reduce_signed B hs).trans hB
  apply exists_line_point_zero_of_diff a D ha
  intro x hx hax
  have ht := (tied_iff_orthogonal_difference g ha hax).2 (by
    rcases hd with h | h
    · simp [h,zDot]
    · simpa [h] using hax)
  have h6 := first_count_eq_six normal hn hf x (mem_points.1 hx)
  obtain ⟨y,hy⟩ := tied_line_has_sparse_refinement normal g hn hf (mem_points.1 hx) ha hax h6 ht
  let X := refineVector (liftVector x) 1 y
  change hitSet normal X 2={g.index a 0,g.index a 1} at hy
  have h6' : (hitSet normal X 1).card=6 := by
    dsimp only [X]
    rw [hitSet_refine_eq _ _ (le_rfl : 1≤1),h6]
  have h2 : (hitSet normal X 2).card=2 := by
    simp [hy,g.different a ha]
  have hAx : (2:ℤ)^2∣zDot A X := by
    apply (mem_hitSet (normal := normal)).1
    simp [hy]
  have hBx : (2:ℤ)^2∣zDot B X := by
    apply (mem_hitSet (normal := normal)).1
    simp [hy]
  have hB'x : (2:ℤ)^2∣zDot B' X := by
    rw [show B'=fun i ↦ s*B i by rfl,dot_signed]
    exact dvd_mul_of_dvd_right hBx s
  intro hzero
  have hoff := (same_offset_iff_diff_ortho hAB hAx hB'x).2 (by
    change zDot D (reduceVector X)=0
    have hredX : reduceVector X=x := reduce_refine_one x y
    rw [hredX,hzero])
  let u := -((zDot A X/(2:ℤ)^2:ℤ):ZMod 2)
  obtain ⟨v,hv⟩ : ∃ v : BinaryVector, zDot a v=1+u := by
    have he := dot_one_fiber a ha (1+u)
    obtain ⟨v,hv⟩ := card_pos.1 (by omega : 0<(univ.filter fun v : BinaryVector ↦ zDot a v=1+u).card)
    exact ⟨v,(mem_filter.1 hv).2⟩
  obtain ⟨i,hi⟩ := hit_three_of_two normal hf X h6' h2 v
  rw [hitSet_refine_next,mem_filter] at hi
  have hi' : i=g.index a 0 ∨ i=g.index a 1 := by
    have hm := hi.1
    rw [hy] at hm
    simpa only [mem_insert,mem_singleton] using hm
  rcases hi' with hi₀ | hi₁
  · have hhit := hi.2
    rw [hi₀] at hhit
    change zDot (reduceVector A) v=u at hhit
    rw [hA,hv] at hhit
    simp at hhit
  · have hhit : (2:ℤ)^3∣zDot B (refineVector X 2 v) := by
      apply (next_dvd_iff hBx v).2
      simpa [B,hi₁] using hi.2
    have hhit' : (2:ℤ)^3∣zDot B' (refineVector X 2 v) := by
      rw [show B'=fun i ↦ s*B i by rfl,dot_signed]
      exact dvd_mul_of_dvd_right hhit s
    have h := (next_dvd_iff hB'x v).1 hhit'
    rw [hB',hv,← hoff] at h
    change 1+u=u at h
    simp at h

/-- No product of fourteen integer linear forms, each primitive at
two, has all of its values divisible by 512. -/
theorem no_split_degree_fourteen_fixed_divisor (normal : Fin 14→IntegerVector)
    (hn : ∀ i,reduceVector (normal i)≠0) :
    ∃ x, ¬(512:ℤ)∣productOfLinearForms normal x := by
  classical
  by_contra! hf
  obtain ⟨g⟩ := groupedFactors_exists normal hn hf
  obtain ⟨a,ha,hd⟩ := exists_repeated_line normal g hn hf
  exact repeated_line_contradiction normal g hn hf (mem_points.1 ha) hd

#print axioms no_split_degree_fourteen_fixed_divisor

end

end SolOvernightFano
