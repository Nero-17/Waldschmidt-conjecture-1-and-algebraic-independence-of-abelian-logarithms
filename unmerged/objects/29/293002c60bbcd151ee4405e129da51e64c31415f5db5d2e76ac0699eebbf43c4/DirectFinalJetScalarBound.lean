import Q484.SignedFull.DirectFinalJetScalar
import Q484.CrystalFull.JetShiftX

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull MvPowerSeries
variable {I J F K V : Type} [Field F] [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem finalScalarSeries_bound (e : Fin n ≃ Col I J) (x : K) (r : ℕ) (d : Fin n →₀ ℕ) :
    ‖coeff d (finalScalarSeries e x r)‖ ≤ (max 1 ‖x‖)^r := by
  classical
  unfold finalScalarSeries
  induction r generalizing d with
  | zero =>
    rw [pow_zero,pow_zero,coeff_one]
    split <;> simp
  | succ r ih =>
    rw [pow_succ',add_mul,map_add,coeff_C_mul,pow_succ']
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (le_max_right _ _) (ih d) (norm_nonneg _) (by positivity)
    · by_cases h : ∃ v, Finsupp.single (e.symm .scalar) 1 + v = d
      · obtain ⟨v,rfl⟩ := h
        rw [jetShift_coeff_X_mul]
        exact (ih v).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      · rw [jetShift_coeff_X_mul_out _ _ _ (not_exists.mp h),norm_zero]
        positivity

theorem finalScalarPolynomial_bound (φ : F →+* K) (z : V → K)
    (e : Fin n ≃ Col I J) (x : F) (r : ℕ) (d : Fin n →₀ ℕ) :
    ‖MvPolynomial.eval₂Hom φ z (finalScalarPolynomial V e x r d)‖ ≤ (max 1 ‖φ x‖)^r := by
  rw [finalScalarPolynomial_eval]
  exact finalScalarSeries_bound _ _ _ _

#print axioms finalScalarPolynomial_bound
end Q484.Signed.Direct
