import Mathlib
namespace Q484.SingleCrystal
open MeasureTheory
set_option Elab.async false

theorem chainResidueCutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ r ≤ R/2, χ r = 0) ∧ (∀ r ≥ R, χ r = 1) ∧
      (∫ r in (0 : ℝ)..R, deriv χ r) = 1 := by
  let χ : ℝ → ℝ := fun r => Real.smoothTransition ((2*r-R)/R)
  have hc : ContDiff ℝ 1 χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hz (r : ℝ) (hr : r ≤ R/2) : χ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)
  have ho (r : ℝ) (hr : R ≤ r) : χ r = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hR).mpr (by linarith))
  refine ⟨χ,hc,hz,ho,?_⟩
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hc.differentiable one_ne_zero x)
    (hc.continuous_deriv le_rfl |>.intervalIntegrable _ _),ho R le_rfl,hz 0 (by linarith),sub_zero]

#print axioms chainResidueCutoff
end Q484.SingleCrystal
