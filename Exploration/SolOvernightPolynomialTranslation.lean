import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Order.Lattice.Nat

namespace SolOvernightFixedDivisor

open MvPolynomial

noncomputable section

def exponentWeight {σ : Type*} (e : σ→₀ℕ) : ℕ :=
  e.sum fun _ n ↦ n

@[simp] theorem exponentWeight_zero {σ : Type*} : exponentWeight (0:σ→₀ℕ)=0 := by
  simp [exponentWeight]

theorem exponentWeight_optionElim {σ : Type*} (e : σ→₀ℕ) (n : ℕ) :
    exponentWeight (e.optionElim n)=n+exponentWeight e := by
  unfold exponentWeight
  rw [Finsupp.sum_option_index _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp

def lowerDegree {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) : ℕ :=
  sInf {n : ℕ | ∃ e : σ→₀ℕ, F.coeff e≠0 ∧ exponentWeight e=n}

theorem lowerDegree_le_of_coeff_ne_zero {σ R : Type*} [CommSemiring R]
    {F : MvPolynomial σ R} {e : σ→₀ℕ} (h : F.coeff e≠0) :
    lowerDegree F≤exponentWeight e :=
  Nat.sInf_le ⟨e,h,rfl⟩

theorem exists_coeff_of_lowerDegree {σ R : Type*} [CommSemiring R]
    {F : MvPolynomial σ R} (hF : F≠0) :
    ∃ e : σ→₀ℕ, F.coeff e≠0 ∧ exponentWeight e=lowerDegree F := by
  obtain ⟨e,he⟩ := exists_coeff_ne_zero hF
  change lowerDegree F ∈ {n : ℕ | ∃ u : σ→₀ℕ, F.coeff u≠0 ∧ exponentWeight u=n}
  unfold lowerDegree
  exact Nat.sInf_mem (s := {n : ℕ | ∃ u : σ→₀ℕ, F.coeff u≠0 ∧ exponentWeight u=n})
    ⟨exponentWeight e,by exact ⟨e,he,rfl⟩⟩

def translate {σ R : Type*} [CommRing R] (a : σ→R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ X i+C (a i)

@[simp] theorem translate_X {σ R : Type*} [CommRing R] (a : σ→R) (i : σ) :
    translate a (X i)=X i+C (a i) := by simp [translate]

@[simp] theorem translate_C {σ R : Type*} [CommRing R] (a : σ→R) (r : R) :
    translate a (C r)=C r := by simp [translate]

@[simp] theorem translate_zero {σ R : Type*} [CommRing R] (F : MvPolynomial σ R) :
    translate 0 F=F := by
  have h : translate (0 : σ→R)=AlgHom.id R (MvPolynomial σ R) := by
    ext i
    simp
  rw [h,AlgHom.id_apply]

theorem translate_injective {σ R : Type*} [CommRing R] (a : σ→R) :
    Function.Injective (translate a) := by
  have h : (translate (-a)).comp (translate a)=AlgHom.id R (MvPolynomial σ R) := by
    ext i : 1
    simp [map_add,← C_add,add_assoc]
  intro F G he
  exact (DFunLike.congr_fun h F).symm.trans
    ((congrArg (translate (-a)) he).trans (DFunLike.congr_fun h G))

theorem eval_translate {σ R : Type*} [CommRing R] (a x : σ→R) (F : MvPolynomial σ R) :
    eval x (translate a F)=eval (fun i ↦ x i+a i) F := by
  have h : (eval x).comp (translate a).toRingHom=eval (fun i ↦ x i+a i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  exact RingHom.congr_fun h F

theorem translate_map {σ R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (a : σ→R) (F : MvPolynomial σ R) :
    map f (translate a F)=translate (fun i ↦ f (a i)) (map f F) := by
  have h : (map f).comp (translate a).toRingHom =
      (translate (fun i ↦ f (a i))).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  exact RingHom.congr_fun h F

def pointMultiplicity {σ R : Type*} [CommRing R] (F : MvPolynomial σ R) (a : σ→R) : ℕ :=
  lowerDegree (translate a F)

theorem translated_optionEquivLeft {σ R : Type*} [CommRing R]
    (a : σ→R) (b : R) (F : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (translate (Option.elim' b a) F)=
      Polynomial.map (translate a).toRingHom ((optionEquivLeft R σ F).taylor (C b)) := by
  let E := (optionEquivLeft R σ).toRingEquiv.toRingHom
  let T : Polynomial (MvPolynomial σ R) →+* Polynomial (MvPolynomial σ R) :=
    (Polynomial.taylorAlgHom (C b)).toRingHom
  have h : E.comp (translate (Option.elim' b a)).toRingHom =
      (Polynomial.mapRingHom (translate a).toRingHom).comp (T.comp E) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [E,T,optionEquivLeft_C,Polynomial.taylor_C]
    · intro i
      cases i <;> simp [E,T,optionEquivLeft_X_none,optionEquivLeft_X_some,optionEquivLeft_C,
        Polynomial.taylor_C,Polynomial.taylor_X]
  exact RingHom.congr_fun h F

#print axioms translated_optionEquivLeft

end

end SolOvernightFixedDivisor
