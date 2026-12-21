import Q484.CrystalFull.JetHeightLogJoint

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

theorem jetHeight_log_clear {I F : Type*} [Field F] (φ : F →+* ℂ)
    (Q : MvPolynomial I F) {den : ℕ} (hd : 0 < den) {D M cost : ℝ}
    (hden : Real.log den ≤ D + cost)
    (hm : Real.log (max 1 (simplexMass (MvPolynomial.map φ Q))) ≤ M + cost) :
    Real.log (max 1 (simplexMass (MvPolynomial.map φ (C (den:F) * Q)))) ≤
      D + M + 2*cost := by
  rw [map_mul,map_C,map_natCast]
  have he : (1:ℝ) ≤ den := by exact_mod_cast hd
  have h : max 1 (simplexMass (C (den:ℂ) * MvPolynomial.map φ Q)) ≤
      (den:ℝ) * max 1 (simplexMass (MvPolynomial.map φ Q)) := by
    refine max_le (one_le_mul_of_one_le_of_one_le he (le_max_left _ _)) ?_
    refine (simplexMass_mul _ _).trans
      (mul_le_mul ?_ (le_max_right _ _) (simplexMass_nonneg _) (by positivity))
    simpa only [Complex.norm_natCast] using (simplexMass_C (ι := I) (den:ℂ))
  refine (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) h).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith

end Q484.CrystalFull
