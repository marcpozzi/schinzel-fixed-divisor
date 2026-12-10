import Exploration.SolOvernightFanoLifting

namespace SolOvernightFano

def normalDifference (a b : IntegerVector) (j : ℕ) : IntegerVector :=
  fun i ↦ (a i-b i)/(2:ℤ)^j

theorem dot_difference {a b : IntegerVector} {j : ℕ} (h : ∀ i,(2:ℤ)^j∣a i-b i)
    (x : IntegerVector) :
    (2:ℤ)^j*zDot (normalDifference a b j) x=zDot a x-zDot b x := by
  have hh (i) := Int.mul_ediv_cancel' (h i)
  simp only [zDot,normalDifference,mul_add,← mul_assoc,hh,sub_mul]
  ring

theorem same_offset_iff_diff_ortho {a b x : IntegerVector} {j : ℕ}
    (h : ∀ i,(2:ℤ)^j∣a i-b i)
    (ha : (2:ℤ)^j∣zDot a x) (hb : (2:ℤ)^j∣zDot b x) :
    -((zDot a x/(2:ℤ)^j:ℤ):ZMod 2) = -((zDot b x/(2:ℤ)^j:ℤ):ZMod 2) ↔
      zDot (reduceVector (normalDifference a b j)) (reduceVector x)=0 := by
  have hq : zDot a x/(2:ℤ)^j-zDot b x/(2:ℤ)^j=zDot (normalDifference a b j) x := by
    apply mul_left_cancel₀ (pow_ne_zero j (by decide : (2:ℤ)≠0))
    rw [mul_sub,Int.mul_ediv_cancel' ha,Int.mul_ediv_cancel' hb,dot_difference h]
  rw [← dot_reduce,← hq,Int.cast_sub,sub_eq_zero,neg_inj]

theorem diff_dvd_two_of_same_reduce {a b : IntegerVector} (h : reduceVector a=reduceVector b) :
    ∀ i,(2:ℤ)^1∣a i-b i := by
  intro i
  rw [pow_one]
  change ((2:ℕ):ℤ)∣a i-b i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun h i

theorem can_align_normals_mod_four {a b : IntegerVector} (h : reduceVector a=reduceVector b)
    (hd : reduceVector (normalDifference a b 1)=0 ∨
      reduceVector (normalDifference a b 1)=reduceVector b) :
    ∃ s : ℤ, (s=1 ∨ s=-1) ∧ ∀ i,(2:ℤ)^2∣a i-s*b i := by
  have hd₁ := diff_dvd_two_of_same_reduce h
  rcases hd with hzero | hsame
  · refine ⟨1,Or.inl rfl,fun i ↦ ?_⟩
    rw [one_mul]
    have he : ((normalDifference a b 1 i : ℤ):ZMod 2)=0 := congrFun hzero i
    have heq := Int.mul_ediv_cancel' (hd₁ i)
    have hdiv : ((2:ℕ):ℤ)∣normalDifference a b 1 i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 he
    rw [show a i-b i=(2:ℤ)*normalDifference a b 1 i by simpa [normalDifference] using heq.symm,
      pow_two]
    exact mul_dvd_mul_left _ hdiv
  · refine ⟨-1,Or.inr rfl,fun i ↦ ?_⟩
    let q := normalDifference a b 1 i+b i
    have hq : (q:ZMod 2)=0 := by
      simp only [q,Int.cast_add]
      have he : ((normalDifference a b 1 i : ℤ):ZMod 2)=(b i : ZMod 2) := congrFun hsame i
      rw [he]
      have hchar : ∀ k : ZMod 2,k+k=0 := by decide
      exact hchar _
    have hdiv : ((2:ℕ):ℤ)∣q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hq
    have heq := Int.mul_ediv_cancel' (hd₁ i)
    have hs : a i-(-1)*b i=(2:ℤ)*q := by
      have ht : (2:ℤ)*normalDifference a b 1 i=a i-b i := by
        simpa [normalDifference] using heq
      dsimp only [q]
      rw [mul_add,ht]
      ring
    rw [hs,pow_two]
    exact mul_dvd_mul_left _ hdiv

theorem reduce_refine_one (x y : BinaryVector) :
    reduceVector (refineVector (liftVector x) 1 y)=x := by
  ext i
  have h2 : (2:ZMod 2)=0 := by decide
  simp [reduceVector,refineVector,liftVector,Int.cast_ofNat,h2]

theorem reduce_signed (b : IntegerVector) {s : ℤ} (hs : s=1∨s=-1) :
    reduceVector (fun i ↦ s*b i)=reduceVector b := by
  ext i
  rcases hs with rfl | rfl
  · simp [reduceVector]
  · simp [reduceVector]

theorem dot_signed (b : IntegerVector) (s : ℤ) (x : IntegerVector) :
    zDot (fun i ↦ s*b i) x=s*zDot b x := by
  simp only [zDot]
  ring

end SolOvernightFano
