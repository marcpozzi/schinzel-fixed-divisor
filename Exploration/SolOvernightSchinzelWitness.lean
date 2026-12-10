import Exploration.SolOvernightStaircaseFeasibilityArithmetic
import Mathlib.Tactic.ComputeDegree

namespace SolOvernightFixedDivisor

open Polynomial

private theorem dvd_eval_of_grid {F : ℤ[X]} {d : ℕ} {M : ℤ}
    (hF : F.natDegree≤d) (hgrid : ∀ n : ℕ, n≤d → M∣F.eval n) (x : ℤ) :
    M∣F.eval x := by
  obtain ⟨c,hc⟩ := SolOvernightStaircase.exists_integral_newton_expansion d F hF
  have hd := SolOvernightStaircase.dvd_factorial_mul_newton_on_grid hc hgrid
  rw [hc,eval_finsetSum]
  apply Finset.dvd_sum
  intro n hn
  rw [eval_mul,eval_C,mul_comm]
  exact (hd n (by simpa using hn)).trans
    (mul_dvd_mul_right (SolOvernightStaircase.factorial_dvd_descPochhammer_eval n x) (c n))

/-- A compact ordinary degree-fourteen form with fixed divisor
divisible by 512. -/
def schinzelDegreeFourteenForm {R : Type*} [CommRing R] (x y z : R) : R :=
  let A := x+y+z
  let B := x*y+x*z+y*z
  let C := x*y*z
  A*(A*B-C)*(A*C^2*(A*B-C)-24*A^7*C+160*B^5-168*A^2*B^4
    +26*A^4*C^2+160*A^6*B^2+2*A^3*B^2*C-8*A^5*B*C)

theorem map_witness {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y z : R) :
    f (schinzelDegreeFourteenForm x y z) = schinzelDegreeFourteenForm (f x) (f y) (f z) := by
  simp only [schinzelDegreeFourteenForm,map_mul,map_add,map_sub,map_pow,map_ofNat]

private theorem witness_swap_xy {R : Type*} [CommRing R] (x y z : R) :
    schinzelDegreeFourteenForm x y z=schinzelDegreeFourteenForm y x z := by
  have ha : x+y+z=y+x+z := by ring
  have hb : x*y+x*z+y*z=y*x+y*z+x*z := by ring
  have hc : x*y*z=y*x*z := by ring
  dsimp only [schinzelDegreeFourteenForm]
  rw [ha,hb,hc]

private theorem witness_swap_yz {R : Type*} [CommRing R] (x y z : R) :
    schinzelDegreeFourteenForm x y z=schinzelDegreeFourteenForm x z y := by
  have ha : x+y+z=x+z+y := by ring
  have hb : x*y+x*z+y*z=x*z+x*y+z*y := by ring
  have hc : x*y*z=x*z*y := by ring
  dsimp only [schinzelDegreeFourteenForm]
  rw [ha,hb,hc]

private theorem witness_degree_in_x (y z : ℤ) :
    (schinzelDegreeFourteenForm X (C y) (C z)).natDegree≤14 := by
  dsimp [schinzelDegreeFourteenForm]
  compute_degree!

private theorem witness_line (y z : ℤ)
    (hg : ∀ n : ℕ, n≤14 → (512:ℤ)∣schinzelDegreeFourteenForm (n:ℤ) y z) (x : ℤ) :
    (512:ℤ)∣schinzelDegreeFourteenForm x y z := by
  let F : ℤ[X] := schinzelDegreeFourteenForm X (C y) (C z)
  have hval (v : ℤ) : F.eval v=schinzelDegreeFourteenForm v y z := by
    change evalRingHom v (schinzelDegreeFourteenForm X (C y) (C z)) = _
    rw [map_witness]
    simp only [coe_evalRingHom,eval_X,eval_C]
  simpa only [hval] using dvd_eval_of_grid (witness_degree_in_x y z)
    (F := F) (fun n hn ↦ (hval n).symm ▸ hg n hn) x

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem witness_grid :
    ∀ x y z : Fin 15, (512:ℤ)∣schinzelDegreeFourteenForm (x.val:ℤ) (y.val:ℤ) (z.val:ℤ) := by
  decide

theorem schinzelDegreeFourteenForm_dvd (x y z : ℤ) :
    (512:ℤ)∣schinzelDegreeFourteenForm x y z := by
  have hx (x' : ℤ) (j k : Fin 15) :
      (512:ℤ)∣schinzelDegreeFourteenForm x' (j.val:ℤ) (k.val:ℤ) := by
    apply witness_line
    intro n hn
    exact witness_grid ⟨n,by omega⟩ j k
  have hy (x' y' : ℤ) (k : Fin 15) :
      (512:ℤ)∣schinzelDegreeFourteenForm x' y' (k.val:ℤ) := by
    rw [witness_swap_xy]
    apply witness_line
    intro n hn
    rw [witness_swap_xy]
    exact hx x' ⟨n,by omega⟩ k
  rw [witness_swap_yz,witness_swap_xy]
  apply witness_line
  intro n hn
  rw [witness_swap_xy,witness_swap_yz]
  exact hy x y ⟨n,by omega⟩

#print axioms schinzelDegreeFourteenForm_dvd

end SolOvernightFixedDivisor
