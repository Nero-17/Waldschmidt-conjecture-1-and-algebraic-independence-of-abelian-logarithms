import Q484.SingleCrystal.ChainResidueSupport

namespace Q484.Height.FW
open Metric Filter Topology Complex
open scoped Classical
noncomputable section

def residuePatch (V : Finset ℂ) (χ : ℝ → ℝ) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∏ x ∈ V, (χ ‖z-x‖ : ℂ)) * H z

theorem residuePatch_far {V : Finset ℂ} {χ : ℝ → ℝ} {R : ℝ}
    (H : ℂ → ℂ) (ho : ∀ r ≥ R, χ r = 1) {z : ℂ}
    (far : ∀ x ∈ V, R < ‖z-x‖) : residuePatch V χ H =ᶠ[𝓝 z] H := by
  have ev : ∀ᶠ w in 𝓝 z, ∀ x ∈ V, R < ‖w-x‖ := by
    apply (eventually_all_finset V).mpr
    intro x hx
    exact (show ContinuousAt (fun w : ℂ => ‖w-x‖) z by fun_prop).eventually (eventually_gt_nhds (far x hx))
  filter_upwards [ev] with w hw
  unfold residuePatch
  rw [Finset.prod_eq_one (fun x hx => by rw [ho _ (hw x hx).le,ofReal_one]),one_mul]

theorem residuePatch_near {V : Finset ℂ} {χ : ℝ → ℝ} {R : ℝ}
    (H : ℂ → ℂ) (ho : ∀ r ≥ R, χ r = 1) {z x : ℂ} (hx : x ∈ V)
    (far : ∀ y ∈ V, y ≠ x → R < ‖z-y‖) :
    residuePatch V χ H =ᶠ[𝓝 z] fun w => (χ ‖w-x‖ : ℂ) * H w := by
  have h := residuePatch_far (V:=V.erase x) H ho (z:=z) (fun y hy =>
    far y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)
  filter_upwards [h] with w hw
  simp only [residuePatch] at hw ⊢
  rw [← Finset.mul_prod_erase V (fun y => (χ ‖w-y‖ : ℂ)) hx,mul_assoc,hw]

theorem residuePatch_regular {V : Finset ℂ} {χ : ℝ → ℝ} {R : ℝ}
    (H : ℂ → ℂ) (ho : ∀ r ≥ R, χ r = 1) {z : ℂ}
    (far : ∀ x ∈ V, R < ‖z-x‖) (ha : AnalyticAt ℂ H z) :
    ContDiffAt ℝ 1 (residuePatch V χ H) z ∧
      fderiv ℝ (residuePatch V χ H) z 1 + I * fderiv ℝ (residuePatch V χ H) z I = 0 := by
  have he := residuePatch_far H ho far
  refine ⟨(ha.contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq, (ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change 1 * deriv H z + I * (I * deriv H z) = 0
  rw [← mul_assoc,I_mul_I]
  ring
#print axioms residuePatch_regular
#print axioms residuePatch_near
end
end Q484.Height.FW
