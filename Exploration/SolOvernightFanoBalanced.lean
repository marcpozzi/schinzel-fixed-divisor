import Exploration.SolOvernightFanoProductBound

namespace SolOvernightFano

open Finset

@[simp] theorem mem_points {x : BinaryVector} : x∈points ↔ x≠0 := by
  simp [points]

theorem hitSet_first_eq {ι : Type*} [Fintype ι] (normal : ι → IntegerVector)
    (x : BinaryVector) :
    hitSet normal (liftVector x) 1=univ.filter fun i ↦ zDot (reduceVector (normal i)) x=0 := by
  classical
  ext i
  simp only [mem_hitSet,pow_one,mem_filter,mem_univ,true_and]
  change ((2:ℕ):ℤ)∣zDot (normal i) (liftVector x) ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,dot_reduce,reduce_lift]

private lemma incidence_sum (normal : Fin 14 → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0) :
    (∑ x∈points,(hitSet normal (liftVector x) 1).card)=42 := by
  classical
  simp only [hitSet_first_eq,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have hi (i : Fin 14) : (∑ x∈points,if zDot (reduceVector (normal i)) x=0 then 1 else 0)=3 := by
    rw [← sum_filter,← card_eq_sum_ones]
    exact same_line_fiber _ (hn i)
  simp [hi]

theorem first_count_eq_six (normal : Fin 14 → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x)
    (x : BinaryVector) (hx : x≠0) :
    (hitSet normal (liftVector x) 1).card=6 := by
  classical
  have htotal := incidence_sum normal hn
  let count (x : BinaryVector) := (hitSet normal (liftVector x) 1).card
  have hlower (y : BinaryVector) : 6≤count y := hit_first_at_least_six normal hn hf (liftVector y)
  have hmem : x∈points := mem_points.2 hx
  have herase := sum_erase_add points count hmem
  change (∑ y∈points,count y)=42 at htotal
  rw [htotal] at herase
  have hrest := sum_le_sum (s := points.erase x) (fun y _ ↦ hlower y)
  rw [sum_const,card_erase_of_mem hmem,points_card,nsmul_eq_mul] at hrest
  have hxlow := hlower x
  norm_num at hrest
  change count x=6
  omega

/-- A product of fourteen primitive 2-adic linear factors with the
hypothetical fixed divisor 512 must have two factors in each Fano
normal class. -/
theorem two_factors_per_class (normal : Fin 14 → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x)
    (a : BinaryVector) (ha : a≠0) :
    (univ.filter fun i ↦ reduceVector (normal i)=a).card=2 := by
  classical
  let S := points.filter fun x ↦ zDot a x=0
  let T := univ.filter fun i : Fin 14 ↦ reduceVector (normal i)=a
  have hS := same_line_fiber a ha
  change S.card=3 at hS
  have htotal : (∑ x∈S,(hitSet normal (liftVector x) 1).card)=18 := by
    rw [sum_congr rfl (fun x hx ↦ first_count_eq_six normal hn hf x (mem_points.1 (mem_filter.1 hx).1)),
      sum_const,hS,nsmul_eq_mul]
    decide
  have hswap : (∑ x∈S,(hitSet normal (liftVector x) 1).card) =
      ∑ i : Fin 14,(S.filter fun x ↦ zDot (reduceVector (normal i)) x=0).card := by
    simp only [hitSet_first_eq,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  have hper (i : Fin 14) : (S.filter fun x ↦ zDot (reduceVector (normal i)) x=0).card =
      1+(if i∈T then 2 else 0) := by
    by_cases hi : i∈T
    · have he : reduceVector (normal i)=a := (mem_filter.1 hi).2
      rw [he]
      simpa [S,hi,filter_filter] using hS
    · have he : reduceVector (normal i)≠a := fun h ↦ hi (mem_filter.2 ⟨mem_univ _,h⟩)
      simpa [S,hi,filter_filter,and_comm] using distinct_line_fiber a (reduceVector (normal i)) ha (hn i) he.symm
  rw [hswap,sum_congr rfl (fun i _ ↦ hper i),sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul, mul_one,← sum_filter,sum_const,nsmul_eq_mul] at htotal
  have heT : (univ.filter (fun i ↦ i∈T))=T := by ext i; simp
  rw [heT] at htotal
  norm_num at htotal
  change T.card=2
  omega

#print axioms two_factors_per_class

end SolOvernightFano
