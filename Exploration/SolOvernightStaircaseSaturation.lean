import MathDiscovery.PrimitiveBinomFixedDivisor
import MathDiscovery.PrimePowerShiftStaircase

namespace SolOvernightStaircase

open MathDiscovery.PrimitiveBinomFixedDivisor MathDiscovery.PrimePowerShiftStaircase

/-- The primitive global extremizer meets the Pólya ceiling as soon as its
leading coefficient can be placed at the prescribed level. -/
theorem saturated_fixedDivisor_exact {p d s M : ℕ} [hp : Fact p.Prime]
    (hs : nzDigits p (d + 1) - 1 ≤ s) :
    HasSLevelFixedDivisor p d s M ↔ M ≤ s + padicValNat p d.factorial := by
  have huv := not_hasSLevelFixedDivisor_polya (p := p) (d := d) (s := s)
  refine ⟨fun h => by by_contra hh; exact huv (hasSLevelFixedDivisor_mono_M (by omega) h), ?_⟩
  have hLne : stirlingBinomExcess d ≠ 0 := (stirlingBinomExcess_pos d).ne'
  have hL : padicValNat p (stirlingBinomExcess d) = nzDigits p (d + 1) - 1 :=
    padicValNat_stirlingBinomExcess d
  have hpowL : p ^ (nzDigits p (d + 1) - 1) ∣ stirlingBinomExcess d := by
    rw [← hL, Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _
  have hnL : ¬ p ^ (nzDigits p (d + 1) - 1 + 1) ∣ stirlingBinomExcess d := by
    intro hdvd
    have hv := Nat.factorization_le_factorization_of_dvd_right (a := p) hdvd
      (pow_ne_zero _ hp.out.ne_zero) hLne
    rw [hp.out.factorization_pow, Finsupp.single_eq_same, Nat.factorization_def _ hp.out,
      ← Nat.padicValNat_def, hL] at hv
    omega
  have hvD : p ^ (nzDigits p (d + 1) - 1 + padicValNat p d.factorial) ∣
      globalPrimBinomFixedDivisor d := by
    rw [globalPrimBinomFixedDivisor, add_comm, pow_add]
    refine Nat.mul_dvd_mul ?_ hpowL
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _
  have hbase : HasSLevelFixedDivisor p d (nzDigits p (d + 1) - 1)
      (nzDigits p (d + 1) - 1 + padicValNat p d.factorial) := by
    refine ⟨primBinomExtremalCoeff d, ?_, ?_, ?_⟩
    · rwa [primBinomExtremalCoeff_self, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    · rwa [primBinomExtremalCoeff_self, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    · intro x
      exact dvd_trans (by exact_mod_cast hvD) (globalPrimBinomFixedDivisor_dvd_eval_extremal d x)
  have hlift (j : ℕ) : HasSLevelFixedDivisor p d ((nzDigits p (d + 1) - 1) + j)
      ((nzDigits p (d + 1) - 1) + j + padicValNat p d.factorial) := by
    induction j with
    | zero => simpa using hbase
    | succ j ih => convert hasSLevelFixedDivisor_succ_succ ih using 1 <;> omega
  intro hM
  apply hasSLevelFixedDivisor_mono_M hM
  convert hlift (s - (nzDigits p (d + 1) - 1)) using 1 <;> omega

#print axioms saturated_fixedDivisor_exact

end SolOvernightStaircase
