import Exploration.SolOvernightFanoLifting
import Mathlib.Data.Nat.Factorization.Basic

namespace SolOvernightFano

open Finset

variable {ι : Type*} [Fintype ι]

def productOfLinearForms (normal : ι → IntegerVector) (x : IntegerVector) : ℤ :=
  ∏ i : ι,zDot (normal i) x

private lemma factorization_eq_hits {normal : ι → IntegerVector} {x : IntegerVector}
    {r : ℕ} (hr : hitSet normal x (r+1)=∅) :
    (productOfLinearForms normal x).natAbs.factorization 2 =
      ∑ j ∈ range r,(hitSet normal x (j+1)).card := by
  classical
  have hnz (i : ι) : zDot (normal i) x≠0 := by
    intro h
    have hm : i ∈ hitSet normal x (r+1) := by simp [h]
    simp [hr] at hm
  let v (i : ι) := (zDot (normal i) x).natAbs.factorization 2
  have hval (i : ι) (j : ℕ) : i∈hitSet normal x j ↔ j≤v i := by
    rw [mem_hitSet,← Nat.cast_ofNat,← Nat.cast_pow,Int.natCast_dvd,
      Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (hnz i))]
  have hle (i : ι) : v i≤r := by
    by_contra! h
    have hm := (hval i (r+1)).2 h
    simp [hr] at hm
  rw [productOfLinearForms, Int.natAbs_prod, Nat.factorization_prod_apply
    (fun i _ ↦ Int.natAbs_ne_zero.mpr (hnz i))]
  symm
  calc
    (∑ j∈range r,(hitSet normal x (j+1)).card) =
        ∑ j∈range r,∑ i : ι,if j+1≤v i then 1 else 0 := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hs : hitSet normal x (j+1)=univ.filter (fun i ↦ j+1≤v i) := by
        ext i
        simp only [mem_filter,mem_univ,true_and,hval]
      rw [hs,card_eq_sum_ones,sum_filter]
    _ = ∑ i : ι,∑ j∈range r,if j+1≤v i then 1 else 0 := sum_comm
    _ = ∑ i : ι,v i := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_filter,← card_eq_sum_ones]
      have he : (range r).filter (fun j ↦ j+1≤v i)=range (v i) := by
        ext j
        simp only [mem_filter,mem_range]
        have := hle i
        omega
      rw [he,card_range]

theorem product_not_dvd_of_empty_and_small_hits {normal : ι → IntegerVector}
    {x : IntegerVector} {r M : ℕ} (hr : hitSet normal x (r+1)=∅)
    (hM : (∑ j∈range r,(hitSet normal x (j+1)).card)<M) :
    ¬(2:ℤ)^M∣productOfLinearForms normal x := by
  have hnz (i : ι) : zDot (normal i) x≠0 := by
    intro h
    have hm : i∈hitSet normal x (r+1) := by simp [h]
    simp [hr] at hm
  have hprod : productOfLinearForms normal x≠0 := Finset.prod_ne_zero_iff.2 (fun i _ ↦ hnz i)
  intro hd
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hprod)).1
    (Int.natCast_dvd.1 (by exact_mod_cast hd))
  rw [factorization_eq_hits hr] at h
  exact (Nat.not_le_of_gt hM) h

theorem hit_first_at_least_six (normal : ι → IntegerVector)
    (hn : ∀ i, reduceVector (normal i)≠0)
    (hf : ∀ x, (512:ℤ)∣productOfLinearForms normal x) (x : IntegerVector) :
    6≤(hitSet normal x 1).card := by
  classical
  by_contra! hx
  obtain ⟨a,ha⟩ := exists_half_hits_refinement normal hn x 1
  let A := refineVector x 1 a
  obtain ⟨b,hb⟩ := exists_half_hits_refinement normal hn A 2
  let B := refineVector A 2 b
  obtain ⟨c,hc⟩ := exists_half_hits_refinement normal hn B 3
  let C := refineVector B 3 c
  have hA : (hitSet normal A 2).card≤2 := by change (hitSet normal A 2).card≤_ at ha; omega
  have hB : (hitSet normal B 3).card≤1 := by change (hitSet normal B 3).card≤_ at hb; omega
  have hC : hitSet normal C 4=∅ := by
    apply card_eq_zero.1
    change (hitSet normal C 4).card≤_ at hc
    omega
  have hsum : (∑ j∈range 3,(hitSet normal C (j+1)).card)<9 := by
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
    change (hitSet normal C 1).card+(hitSet normal C 2).card+(hitSet normal C 3).card<9
    dsimp only [C,B,A]
    rw [hitSet_refine_eq normal _ (by decide : 1≤3),hitSet_refine_eq normal _ (by decide : 1≤2),
      hitSet_refine_eq normal _ (by decide : 1≤1),hitSet_refine_eq normal _ (by decide : 2≤3),
      hitSet_refine_eq normal _ (by decide : 2≤2),hitSet_refine_eq normal _ (by decide : 3≤3)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (show (hitSet normal x 1).card≤5 by omega) hA) hB) (by decide)
  exact (product_not_dvd_of_empty_and_small_hits hC hsum) (hf C)

#print axioms hit_first_at_least_six

end SolOvernightFano
