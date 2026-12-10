import Exploration.SolOvernightSchinzelWitness
import Exploration.SolOvernightHomogeneousFixedDivisorBound

namespace SolOvernightFixedDivisor

open MvPolynomial

noncomputable section

def schinzelTernaryForm : MvPolynomial (Fin 3) ℤ :=
  schinzelDegreeFourteenForm (X 0) (X 1) (X 2)

theorem schinzelTernaryForm_isHomogeneous : schinzelTernaryForm.IsHomogeneous 14 := by
  let x : MvPolynomial (Fin 3) ℤ := X 0
  let y : MvPolynomial (Fin 3) ℤ := X 1
  let z : MvPolynomial (Fin 3) ℤ := X 2
  let A := x+y+z
  let B := x*y+x*z+y*z
  let C := x*y*z
  have hx : x.IsHomogeneous 1 := isHomogeneous_X ℤ 0
  have hy : y.IsHomogeneous 1 := isHomogeneous_X ℤ 1
  have hz : z.IsHomogeneous 1 := isHomogeneous_X ℤ 2
  have ha : A.IsHomogeneous 1 := (hx.add hy).add hz
  have hb : B.IsHomogeneous 2 := ((hx.mul hy).add (hx.mul hz)).add (hy.mul hz)
  have hc : C.IsHomogeneous 3 := (hx.mul hy).mul hz
  have habc : (A*B-C).IsHomogeneous 3 := (ha.mul hb).sub hc
  have h0 : (A*C^2*(A*B-C)).IsHomogeneous 10 := (ha.mul (hc.pow 2)).mul habc
  have h1 : (24*A^7*C).IsHomogeneous 10 :=
    ((isHomogeneous_C (σ := Fin 3) (24:ℤ)).mul (ha.pow 7)).mul hc
  have h2 : (160*B^5).IsHomogeneous 10 :=
    (isHomogeneous_C (σ := Fin 3) (160:ℤ)).mul (hb.pow 5)
  have h3 : (168*A^2*B^4).IsHomogeneous 10 :=
    ((isHomogeneous_C (σ := Fin 3) (168:ℤ)).mul (ha.pow 2)).mul (hb.pow 4)
  have h4 : (26*A^4*C^2).IsHomogeneous 10 :=
    ((isHomogeneous_C (σ := Fin 3) (26:ℤ)).mul (ha.pow 4)).mul (hc.pow 2)
  have h5 : (160*A^6*B^2).IsHomogeneous 10 :=
    ((isHomogeneous_C (σ := Fin 3) (160:ℤ)).mul (ha.pow 6)).mul (hb.pow 2)
  have h6 : (2*A^3*B^2*C).IsHomogeneous 10 :=
    (((isHomogeneous_C (σ := Fin 3) (2:ℤ)).mul (ha.pow 3)).mul (hb.pow 2)).mul hc
  have h7 : (8*A^5*B*C).IsHomogeneous 10 :=
    (((isHomogeneous_C (σ := Fin 3) (8:ℤ)).mul (ha.pow 5)).mul hb).mul hc
  exact (ha.mul habc).mul (((((((h0.sub h1).add h2).sub h3).add h4).add h5).add h6).sub h7)

private lemma sum_variable_ne_zero {i j : Fin 3} (hij : i≠j) :
    (X i+X j : MvPolynomial (Fin 3) (ZMod 2))≠0 := by
  intro h
  have he := congrArg (eval (fun k : Fin 3 ↦ if k=i then (1:ZMod 2) else 0)) h
  simpa [Ne.symm hij] using he

theorem schinzelTernaryForm_residue_ne_zero :
    residuePolynomial (p := 2) schinzelTernaryForm≠0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : MvPolynomial (Fin 3) (ZMod 2) := X 0
  let y : MvPolynomial (Fin 3) (ZMod 2) := X 1
  let z : MvPolynomial (Fin 3) (ZMod 2) := X 2
  let A := x+y+z
  let B := x*y+x*z+y*z
  let C := x*y*z
  have hA : A≠0 := by
    intro h
    have hh := congrArg (eval (fun i : Fin 3 ↦ if i=0 then (1:ZMod 2) else 0)) h
    simpa [A,x,y,z] using hh
  have hC : C≠0 := mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)
  have habc : A*B-C=(x+y)*(x+z)*(y+z) := by dsimp [A,B,C]; ring
  have hABC : A*B-C≠0 := by
    rw [habc]
    exact mul_ne_zero (mul_ne_zero (sum_variable_ne_zero (by decide))
      (sum_variable_ne_zero (by decide))) (sum_variable_ne_zero (by decide))
  have hm : residuePolynomial (p := 2) schinzelTernaryForm =
      schinzelDegreeFourteenForm x y z := by
    change MvPolynomial.map (Int.castRingHom (ZMod 2))
      (schinzelDegreeFourteenForm (X 0) (X 1) (X 2))=_
    rw [map_witness]
    simp [x,y,z]
  rw [hm]
  have h2n : ((2:ℕ):MvPolynomial (Fin 3) (ZMod 2))=0 := by
    simpa only [map_natCast,map_zero] using congrArg (MvPolynomial.C (σ := Fin 3)) (ZMod.natCast_self 2)
  have hcoeff (k : ℕ) : (((2*k : ℕ) : MvPolynomial (Fin 3) (ZMod 2)))=0 := by
    rw [Nat.cast_mul,h2n,zero_mul]
  change A*(A*B-C)*(A*C^2*(A*B-C)-24*A^7*C+160*B^5-168*A^2*B^4
    +26*A^4*C^2+160*A^6*B^2+2*A^3*B^2*C-8*A^5*B*C)≠0
  have h24 : (24:MvPolynomial (Fin 3) (ZMod 2))=0 := hcoeff 12
  have h160 : (160:MvPolynomial (Fin 3) (ZMod 2))=0 := hcoeff 80
  have h168 : (168:MvPolynomial (Fin 3) (ZMod 2))=0 := hcoeff 84
  have h26 : (26:MvPolynomial (Fin 3) (ZMod 2))=0 := hcoeff 13
  have h8 : (8:MvPolynomial (Fin 3) (ZMod 2))=0 := hcoeff 4
  have h2 : (2 : MvPolynomial (Fin 3) (ZMod 2))=0 := hcoeff 1
  simp only [h24,h160,h168,h26,h2,h8,zero_mul,sub_zero,add_zero]
  exact mul_ne_zero (mul_ne_zero hA hABC) (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hC)) hABC)

theorem schinzelTernaryForm_dvd (x : Fin 3 → ℤ) : (512:ℤ)∣eval x schinzelTernaryForm := by
  rw [schinzelTernaryForm,map_witness,eval_X,eval_X,eval_X]
  exact schinzelDegreeFourteenForm_dvd _ _ _

#print axioms schinzelTernaryForm_isHomogeneous
#print axioms schinzelTernaryForm_residue_ne_zero
#print axioms schinzelTernaryForm_dvd

end

end SolOvernightFixedDivisor
