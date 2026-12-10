import Exploration.SolOvernightFanoIncidence
import Mathlib.Data.Nat.Choose.Factorization

namespace SolOvernightFano

open Finset

abbrev IntegerVector := Fin 3 → ℤ

def reduceVector (v : IntegerVector) : BinaryVector := fun i ↦ (v i : ZMod 2)

def liftVector (v : BinaryVector) : IntegerVector := fun i ↦ (v i).val

def refineVector (x : IntegerVector) (level : ℕ) (direction : BinaryVector) : IntegerVector :=
  fun i ↦ x i+(2:ℤ)^level*liftVector direction i

@[simp] theorem reduce_lift (a : BinaryVector) : reduceVector (liftVector a)=a := by
  ext i
  simp [reduceVector,liftVector]

theorem dot_reduce (a b : IntegerVector) :
    ((zDot a b : ℤ) : ZMod 2)=zDot (reduceVector a) (reduceVector b) := by
  simp [zDot,reduceVector]

theorem dot_refine (a x : IntegerVector) (level : ℕ) (y : BinaryVector) :
    zDot a (refineVector x level y)=zDot a x+(2:ℤ)^level*zDot a (liftVector y) := by
  simp only [zDot,refineVector]
  ring

theorem dvd_dot_refine_iff {a x : IntegerVector} {j k : ℕ} (hj : j≤k) (y : BinaryVector) :
    (2:ℤ)^j∣zDot a (refineVector x k y) ↔ (2:ℤ)^j∣zDot a x := by
  rw [dot_refine]
  have hd := (pow_dvd_pow (2:ℤ) hj).trans
    (dvd_mul_right ((2:ℤ)^k) (zDot a (liftVector y)))
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using dvd_sub h hd,
    fun h ↦ dvd_add h hd⟩

theorem next_dvd_iff {a x : IntegerVector} {j : ℕ}
    (h : (2:ℤ)^j∣zDot a x) (y : BinaryVector) :
    (2:ℤ)^(j+1)∣zDot a (refineVector x j y) ↔
      zDot (reduceVector a) y = -((zDot a x/(2:ℤ)^j:ℤ):ZMod 2) := by
  have he : (2:ℤ)^j*(zDot a x/(2:ℤ)^j)=zDot a x := Int.mul_ediv_cancel' h
  have hex : zDot a (refineVector x j y)=(2:ℤ)^j*(zDot a x/(2:ℤ)^j + zDot a (liftVector y)) := by
    rw [dot_refine,mul_add,he]
  rw [hex,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero j (by decide : (2:ℤ)≠0))]
  change ((2:ℕ):ℤ)∣zDot a x/(2:ℤ)^j+zDot a (liftVector y) ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,dot_reduce,reduce_lift]
  rw [add_comm,add_eq_zero_iff_eq_neg]

def hitSet {ι : Type*} [Fintype ι] (normal : ι → IntegerVector) (x : IntegerVector) (j : ℕ) :
    Finset ι :=
  univ.filter fun i ↦ (2:ℤ)^j∣zDot (normal i) x

@[simp] theorem mem_hitSet {ι : Type*} [Fintype ι] {normal : ι → IntegerVector}
    {x : IntegerVector} {j : ℕ} {i : ι} :
    i∈hitSet normal x j ↔ (2:ℤ)^j∣zDot (normal i) x := by
  simp [hitSet]

theorem hitSet_refine_eq {ι : Type*} [Fintype ι] (normal : ι → IntegerVector)
    (x : IntegerVector) {j k : ℕ} (hj : j≤k) (y : BinaryVector) :
    hitSet normal (refineVector x k y) j=hitSet normal x j := by
  classical
  ext i
  simp [dvd_dot_refine_iff hj]

theorem hitSet_refine_next {ι : Type*} [Fintype ι] (normal : ι → IntegerVector)
    (x : IntegerVector) (j : ℕ) (y : BinaryVector) :
    hitSet normal (refineVector x j y) (j+1) =
     (hitSet normal x j).filter (fun i ↦
       zDot (reduceVector (normal i)) y = -((zDot (normal i) x/(2:ℤ)^j:ℤ):ZMod 2)) := by
  classical
  ext i
  simp only [mem_hitSet,mem_filter]
  constructor
  · intro h
    have h₀ := (dvd_dot_refine_iff (le_refl j) y).1
      ((pow_dvd_pow (2:ℤ) (by omega : j≤j+1)).trans h)
    exact ⟨h₀,(next_dvd_iff h₀ y).1 h⟩
  · rintro ⟨h,h'⟩
    exact (next_dvd_iff h y).2 h'

theorem sum_hits_over_directions {ι : Type*} [Fintype ι]
    (normal : ι → IntegerVector) (hn : ∀ i, reduceVector (normal i)≠0)
    (x : IntegerVector) (j : ℕ) :
    (∑ y : BinaryVector, (hitSet normal (refineVector x j y) (j+1)).card) =
      4*(hitSet normal x j).card := by
  classical
  simp only [hitSet_refine_next,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have h (i : ι) :
      (∑ y : BinaryVector, if zDot (reduceVector (normal i)) y =
        -((zDot (normal i) x/(2:ℤ)^j:ℤ):ZMod 2) then 1 else 0) = 4 := by
    rw [← sum_filter,← card_eq_sum_ones]
    exact dot_one_fiber _ (hn i) _
  rw [sum_congr rfl (fun i _ ↦ h i),sum_const,nsmul_eq_mul,mul_comm]
  rw [← card_eq_sum_ones]
  rfl

theorem exists_half_hits_refinement {ι : Type*} [Fintype ι]
    (normal : ι → IntegerVector) (hn : ∀ i, reduceVector (normal i)≠0)
    (x : IntegerVector) (j : ℕ) :
    ∃ y : BinaryVector,
      (hitSet normal (refineVector x j y) (j+1)).card ≤ (hitSet normal x j).card/2 := by
  classical
  by_contra! h
  have hsum := sum_hits_over_directions normal hn x j
  have hle := sum_le_sum (s := (univ : Finset BinaryVector)) (fun y _ ↦
    Nat.succ_le_of_lt (h y))
  have hcard : Fintype.card BinaryVector=8 := by decide
  simp only [sum_const,card_univ,nsmul_eq_mul,hcard,hsum] at hle
  omega

end SolOvernightFano
