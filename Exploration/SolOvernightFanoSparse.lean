import Exploration.SolOvernightFanoProductBound

namespace SolOvernightFano

open Finset

variable {ι : Type*} [Fintype ι]

theorem hit_two_at_least_two (normal : ι → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x)
    (x : IntegerVector) (hx : (hitSet normal x 1).card=6) :
    2≤(hitSet normal x 2).card := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := exists_half_hits_refinement normal hn x 2
  let A := refineVector x 2 a
  have hA : hitSet normal A 3=∅ := by
    apply card_eq_zero.1
    change (hitSet normal A 3).card≤_ at ha
    omega
  have hsum : (∑ j∈range 2,(hitSet normal A (j+1)).card)<9 := by
    rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
    change (hitSet normal A 1).card+(hitSet normal A 2).card<9
    dsimp only [A]
    rw [hitSet_refine_eq normal _ (by decide : 1≤2),
      hitSet_refine_eq normal _ (by decide : 2≤2),hx]
    omega
  exact (product_not_dvd_of_empty_and_small_hits hA hsum) (hf A)

theorem hit_three_of_two (normal : ι → IntegerVector)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x)
    (x : IntegerVector) (hx : (hitSet normal x 1).card=6)
    (h2 : (hitSet normal x 2).card=2) (y : BinaryVector) :
    (hitSet normal (refineVector x 2 y) 3).Nonempty := by
  classical
  by_contra! h
  have hempty : hitSet normal (refineVector x 2 y) 3=∅ := h
  have hsum : (∑ j∈range 2,(hitSet normal (refineVector x 2 y) (j+1)).card)<9 := by
    rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
    change (hitSet normal (refineVector x 2 y) 1).card+(hitSet normal (refineVector x 2 y) 2).card<9
    rw [hitSet_refine_eq normal _ (by decide : 1≤2),hitSet_refine_eq normal _ (by decide : 2≤2),hx,h2]
    decide
  exact (product_not_dvd_of_empty_and_small_hits hempty hsum) (hf _)

theorem two_hits_share_class (normal : ι → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x)
    (x : IntegerVector) (hx : (hitSet normal x 1).card=6)
    {i j : ι} (hij : i≠j) (h2 : (hitSet normal x 2).card=2)
    (hi : i∈hitSet normal x 2) (hj : j∈hitSet normal x 2) :
    reduceVector (normal i)=reduceVector (normal j) := by
  classical
  by_contra hne
  let u := -((zDot (normal i) x/4:ℤ):ZMod 2)
  let v := -((zDot (normal j) x/4:ℤ):ZMod 2)
  obtain ⟨y,hy,hz⟩ := exists_dot_pair_eq _ _ (hn i) (hn j) hne (1+u) (1+v)
  have hnot_u : zDot (reduceVector (normal i)) y≠u := by simp [hy]
  have hnot_v : zDot (reduceVector (normal j)) y≠v := by simp [hz]
  obtain ⟨k,hk⟩ := hit_three_of_two normal hf x hx h2 y
  rw [hitSet_refine_next,mem_filter] at hk
  have hpair : hitSet normal x 2={i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · simpa [insert_subset_iff] using And.intro hi hj
    · simp [h2,hij]
  rw [hpair] at hk
  rcases mem_insert.1 hk.1 with rfl | he
  · exact hnot_u (by simpa [u] using hk.2)
  · have he' : k=j := mem_singleton.1 he
    subst k
    exact hnot_v (by simpa [v] using hk.2)

end SolOvernightFano
