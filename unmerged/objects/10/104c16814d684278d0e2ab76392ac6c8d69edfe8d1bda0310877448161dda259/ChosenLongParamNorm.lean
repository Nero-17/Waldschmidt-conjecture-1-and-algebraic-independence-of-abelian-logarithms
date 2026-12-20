import Q484.HeightDisk.LongGroupEquiv
import Q484.HeightDisk.FlowUnit
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
include h1 h2 h3 h4 h6 hw hflow
set_option maxHeartbeats 1200000

theorem longPoint_param_norm (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0) :
    ‖-longPointX E W T q / longPointY E W T q‖ = ‖q‖ := by
  rw [← (longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2.2.2.2.1,
    norm_mul,(flowUnit p E W T h1 h2 h3 h4 h6 hw hflow).2 q hq,mul_one]

noncomputable def longAffineParam (A : WeierstrassCurve K) : A.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -x/y

variable [E.IsElliptic]

theorem longGroupPoint_param_norm (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖longAffineParam E (longGroupPoint E W T q)‖ = ‖q‖ := by
  by_cases hn : q = 0
  · rw [hn,longGroupPoint_zero]; rfl
  have h := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn
  have eq : E.toAffine.Equation (longPointX E W T q) (longPointY E W T q) := by
    rw [equation_iff]
    linear_combination h.1
  rw [longGroupPoint_some E W T q hn eq]
  exact longPoint_param_norm p E W T h1 h2 h3 h4 h6 hw hflow q hq hn

theorem longGroupEquiv_param_norm {H : AddSubgroup E.toAffine.Point}
    (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (P : H) : ‖longAffineParam E P.val‖ = ‖(e.symm P).val‖ := by
  have h := longGroupPoint_param_norm p E W T h1 h2 h3 h4 h6 hw hflow
    (e.symm P).val (e.symm P).property
  rwa [← he,e.apply_symm_apply] at h

#print axioms longPoint_param_norm
#print axioms longGroupEquiv_param_norm
end Q484.HeightDisk
