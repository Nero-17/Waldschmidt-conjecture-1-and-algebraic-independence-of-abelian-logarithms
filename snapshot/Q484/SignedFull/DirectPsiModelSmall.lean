import Q484.SignedFull.DirectPsiModelRecv
import Q484.HeightFull.ChosenGridReciprocal

namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries
open scoped Classical

variable {F L I : Type} [NormedField F] [NumberField F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]

theorem psiModelSmall_iff (q : ℕ) (σ : F →+* L) (x : F) :
    (‖σ (x⁻¹)‖ * (q:ℝ)^6 < 1 ∧ σ (x⁻¹) ≠ 0) ↔ (q:ℝ)^6 < ‖σ x‖ := by
  rw [map_inv₀,norm_inv,Ne,inv_eq_zero]
  constructor
  · rintro ⟨h,hn⟩
    rwa [inv_mul_lt_iff₀ (norm_pos_iff.mpr hn),mul_one] at h
  · intro h
    have hn : 0 < ‖σ x‖ := lt_of_le_of_lt (by positivity) h
    exact ⟨(inv_mul_lt_iff₀ hn).mpr (by simpa using h),norm_pos_iff.mp hn⟩

theorem psiModelSmall (E : WeierstrassCurve F) (W T : PowerSeries F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (σ : F →+* L)
    (x : I → F) (hx : ∀ i, (q:ℝ)^12 ≤ ‖σ (x i)‖) :
    UnitBound ((q:ℝ)^3) (PowerSeries.map σ (scalarSeries (longX W⁻¹ T E.b₂))) ∧
    ∀ i, ‖σ ((x i)⁻¹)‖ * (q:ℝ)^6 < 1 ∧ σ ((x i)⁻¹) ≠ 0 :=
  ⟨psiModelUnitBound E W T h1 h2 h3 h4 h6 hw hflow q σ,
    fun i => Q484.Height.chosenReciprocalSmall q σ (x i) (hx i)⟩

#print axioms psiModelSmall_iff
#print axioms psiModelSmall
end Q484.Signed.Direct
