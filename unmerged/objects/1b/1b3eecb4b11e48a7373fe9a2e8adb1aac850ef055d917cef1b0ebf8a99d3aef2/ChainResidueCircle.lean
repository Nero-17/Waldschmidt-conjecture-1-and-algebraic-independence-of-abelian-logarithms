import Q484.SingleCrystal.ChainResidueSupport
import Q484.HeightComplex.MarkedRainerCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
namespace Q484.Height
open FW Real
set_option Elab.async false

theorem chainResidueCircle (χ : ℝ → ℝ) (H : ℂ → ℂ) (x : ℂ) (r : ℝ)
    (hr : 0 < r) (ha : ∀ t, t ≠ x → ‖t-x‖ ≤ r → AnalyticAt ℂ H t) :
    r • (∫ θ in -π..π, residueDensity χ H x (x+circleMap 0 r θ)) =
      ((deriv χ r : ℝ) : ℂ)*(2*Real.pi)*FW.res H x := by
  let f := fun θ => residueDensity χ H x (x+circleMap 0 r θ)
  have hp : Function.Periodic f (2*π) := by
    intro θ
    simp only [f, periodic_circleMap 0 r θ]
  have he := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add] at he
  change r • (∫ θ in -π..π, f θ) = _
  rw [he, markedRainerCircle H x r hr ha, smul_eq_mul, circleIntegral,
    ← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro θ _
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [f, residueDensity, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr,
    deriv_circleMap, Complex.real_smul, smul_eq_mul]
  simp only [circleMap,zero_add]
  field_simp [Complex.I_ne_zero]
  <;> ring

#print axioms chainResidueCircle
end Q484.Height
