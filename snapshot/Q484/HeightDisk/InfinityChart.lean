import Q484.HeightDisk.LongW
import Q484.HeightDisk.LongField

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1600000

/-- The infinity chart in coordinates t = -x/y and w = -1/y. -/
def InfinityChart (E : WeierstrassCurve K) (w : PowerSeries K) : Prop :=
  w = X^3 + C E.a₁ * X * w + C E.a₂ * X^2 * w + C E.a₃ * w^2 +
    C E.a₄ * X * w^2 + C E.a₆ * w^3

/-- Partial derivative of the chart equation (left minus right) with respect to w. -/
noncomputable def chartVelocity (E : WeierstrassCurve K) (w : PowerSeries K) : PowerSeries K :=
  1 - X * C E.a₁ - X^2 * C E.a₂ - C (2*E.a₃) * w -
    X * C (2*E.a₄) * w - C (3*E.a₆) * w^2

theorem chart_normalize (E : WeierstrassCurve K) (w : PowerSeries K)
    (h0 : constantCoeff w = 0) (hw : InfinityChart E w) :
    ∃ W : PowerSeries K, w = X^3 * W ∧ LongWEquation E W ∧
      chartVelocity E w = longField E W := by
  let D : PowerSeries K := 1 - C E.a₁ * X - C E.a₂ * X^2 - C E.a₃ * w -
    C E.a₄ * X * w - C E.a₆ * w^2
  have hd : constantCoeff D = 1 := by simp [D,h0]
  unfold InfinityChart at hw
  have hm : w * D = X^3 := by
    unfold D
    linear_combination hw
  have he : w = X^3 * D⁻¹ := by
    rw [← hm,mul_assoc,PowerSeries.mul_inv_cancel D (by rw [hd]; exact one_ne_zero),mul_one]
  refine ⟨D⁻¹,he,?_,?_⟩
  · rw [he] at hw
    unfold LongWEquation
    apply mul_left_cancel₀ (pow_ne_zero 3 (PowerSeries.X_ne_zero (R := K)))
    linear_combination hw
  · rw [he]
    unfold chartVelocity longField
    ring

#print axioms chart_normalize
end Q484.HeightDisk
