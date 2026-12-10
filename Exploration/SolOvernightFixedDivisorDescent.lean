import Exploration.SolOvernightFixedDivisorScaling
import Mathlib.Data.Nat.Choose.Factorization

namespace SolOvernightFixedDivisor

open MvPolynomial

noncomputable section

variable {σ : Type*} {p : ℕ} [hp : Fact p.Prime]

def residuePolynomial (F : MvPolynomial σ ℤ) : MvPolynomial σ (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) F

private lemma liftResidue (a : σ → ZMod p) :
    (fun i ↦ ((a i).val : ℤ) : σ → ℤ) |> fun b ↦ (fun i ↦ (b i : ZMod p)) = a := by
  ext i
  simp

private theorem eval_at_restriction {F G : MvPolynomial σ ℤ} {b : ℕ} {a : σ → ℤ}
    (hG : scaleVariables (p:ℤ) (translate a F)=C ((p:ℤ)^b)*G) (y : σ → ℤ) :
    eval (fun i ↦ (p:ℤ)*y i+a i) F=(p:ℤ)^b*eval y G := by
  have h := congrArg (fun H : MvPolynomial σ ℤ ↦ eval y H) hG
  rw [eval_scaleVariables,eval_translate,map_mul,eval_C] at h
  exact h

theorem exists_eval_not_dvd_of_residue_degree
    (hgrid : ∀ F : MvPolynomial σ (ZMod p), F≠0 →
      ∃ a : σ → ZMod p, pointMultiplicity F a ≤ F.totalDegree/p)
    (F : MvPolynomial σ ℤ) (hF : residuePolynomial (p := p) F≠0) :
    ∃ x : σ → ℤ,
      ¬(p:ℤ)^(((residuePolynomial (p := p) F).totalDegree).factorial.factorization p+1)∣eval x F := by
  let Q := residuePolynomial (p := p) F
  generalize hn : Q.totalDegree = n
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    have hn' : (residuePolynomial (p := p) F).totalDegree=n := hn
    by_cases hz : n=0
    · let c := (residuePolynomial (p := p) F).coeff 0
      have hc : residuePolynomial (p := p) F=C c := (totalDegree_eq_zero_iff_eq_C).1 (hn'.trans hz)
      have hcn : c≠0 := by intro he; exact hF (by rw [hc,he,C_0])
      refine ⟨0,?_⟩
      have he : (eval (0 : σ → ℤ) F : ZMod p) = c := by
        rw [← zmod_eval_map_int]
        change eval (fun i ↦ ((0 : σ → ℤ) i : ZMod p)) (residuePolynomial (p := p) F)=c
        rw [hc,eval_C]
      simp only [hz,Nat.factorial_zero,Nat.factorization_one,Finsupp.zero_apply,zero_add,pow_one]
      intro h
      exact hcn (he ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h)
    obtain ⟨a,ha⟩ := hgrid (residuePolynomial (p := p) F) hF
    let A := fun i ↦ ((a i).val : ℤ)
    have hA : (fun i ↦ (A i : ZMod p))=a := liftResidue a
    obtain ⟨b,hb,G,hG,hGn,hGd⟩ := restriction_content_bound (p := p) F A hF
    change b≤pointMultiplicity (residuePolynomial (p := p) F) (fun i ↦ (A i : ZMod p)) at hb
    rw [hA] at hb
    have hbdiv : b≤n/p := hb.trans (by rwa [← hn'])
    have hGd' : (residuePolynomial (p := p) G).totalDegree≤b := hGd
    have hsmall : (residuePolynomial (p := p) G).totalDegree<n :=
      (hGd'.trans hbdiv).trans_lt (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp.out.one_lt)
    obtain ⟨y,hy⟩ := ih _ hsmall G hGn rfl
    let v := ((residuePolynomial (p := p) G).totalDegree).factorial.factorization p
    have hv : v≤b.factorial.factorization p := Nat.factorization_le_factorization_of_dvd_right
      (Nat.factorial_dvd_factorial hGd') (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    have hpb : p*b≤n := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right p hbdiv).trans (Nat.div_mul_le_self _ _)
    have hbound : b+v≤n.factorial.factorization p := by
      have hg := Nat.factorization_le_factorization_of_dvd_right (a := p)
        (Nat.factorial_dvd_factorial hpb) (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      rw [Nat.factorization_factorial_mul hp.out] at hg
      omega
    refine ⟨fun i ↦ (p:ℤ)*y i+A i,?_⟩
    intro hh
    apply hy
    have hval := eval_at_restriction hG y
    have hpow : (p:ℤ)^(b+(v+1))∣eval (fun i ↦ (p:ℤ)*y i+A i) F :=
      (pow_dvd_pow _ (by omega : b+(v+1)≤n.factorial.factorization p+1)).trans hh
    have hpz : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
    rw [hval,pow_add,mul_dvd_mul_iff_left (pow_ne_zero b hpz)] at hpow
    exact hpow

/-- A bound on the multiplicity of one primitive residue box, together
with the general affine grid bound for later boxes, gives a factorial
bound for the fixed divisor. -/
theorem primitive_residue_fixedDivisor_bound
    (hgrid : ∀ F : MvPolynomial σ (ZMod p), F≠0 →
      ∃ a : σ → ZMod p, pointMultiplicity F a ≤ F.totalDegree/p)
    (F : MvPolynomial σ ℤ) (hF : residuePolynomial (p := p) F≠0)
    (a : σ → ZMod p) {t : ℕ} (ha : pointMultiplicity (residuePolynomial (p := p) F) a≤t) :
    ∃ x : σ → ℤ, ¬(p:ℤ)^(((p*t).factorial.factorization p)+1)∣eval x F := by
  let A := fun i ↦ ((a i).val : ℤ)
  have hA : (fun i ↦ (A i : ZMod p))=a := liftResidue a
  obtain ⟨b,hb,G,hG,hGn,hGd⟩ := restriction_content_bound (p := p) F A hF
  change b≤pointMultiplicity (residuePolynomial (p := p) F) (fun i ↦ (A i : ZMod p)) at hb
  rw [hA] at hb
  obtain ⟨y,hy⟩ := exists_eval_not_dvd_of_residue_degree hgrid G hGn
  let v := ((residuePolynomial (p := p) G).totalDegree).factorial.factorization p
  have hv : v≤b.factorial.factorization p := Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_dvd_factorial hGd) (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hbound : b+v≤(p*t).factorial.factorization p := by
    have hg := Nat.factorization_le_factorization_of_dvd_right (a := p)
      (Nat.factorial_dvd_factorial (Nat.mul_le_mul_left p (hb.trans ha)))
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    rw [Nat.factorization_factorial_mul hp.out] at hg
    omega
  refine ⟨fun i ↦ (p:ℤ)*y i+A i,?_⟩
  intro hh
  apply hy
  have hval := eval_at_restriction hG y
  have hpow : (p:ℤ)^(b+(v+1))∣eval (fun i ↦ (p:ℤ)*y i+A i) F :=
    (pow_dvd_pow _ (by omega : b+(v+1)≤(p*t).factorial.factorization p+1)).trans hh
  have hpz : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  rw [hval,pow_add,mul_dvd_mul_iff_left (pow_ne_zero b hpz)] at hpow
  exact hpow

#print axioms primitive_residue_fixedDivisor_bound

end

end SolOvernightFixedDivisor
