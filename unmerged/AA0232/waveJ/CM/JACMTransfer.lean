import Mathlib

namespace Q484.JointCrystal

variable {K E F : Type*} [Field K] [Field E] [Field F]

theorem cmSeries_reflect (σ : K →+* E) {a b : PowerSeries K}
    (h : PowerSeries.map σ a = PowerSeries.map σ b) : a = b := by
  ext n
  apply σ.injective
  simpa only [PowerSeries.coeff_map] using
    congrArg (PowerSeries.coeff n) h

theorem cmSeries_reflect_mul (σ : K →+* E) {a b c d : PowerSeries K}
    (h : PowerSeries.map σ a * PowerSeries.map σ b =
      PowerSeries.map σ c * PowerSeries.map σ d) : a * b = c * d := by
  apply cmSeries_reflect σ
  simpa only [map_mul] using h

theorem cmSeries_reflect_cleared (σ : K →+* E)
    {a b c u v w : PowerSeries K}
    (h : PowerSeries.map σ a * PowerSeries.map σ b * PowerSeries.map σ w =
      PowerSeries.map σ c * PowerSeries.map σ u * PowerSeries.map σ v) :
    a * b * w = c * u * v := by
  apply cmSeries_reflect σ
  simpa only [map_mul] using h

theorem cmSeries_transfer_cleared (σ : K →+* E) (τ : K →+* F)
    {a b c u v w : PowerSeries K}
    (h : PowerSeries.map σ a * PowerSeries.map σ b * PowerSeries.map σ w =
      PowerSeries.map σ c * PowerSeries.map σ u * PowerSeries.map σ v) :
    PowerSeries.map τ a * PowerSeries.map τ b * PowerSeries.map τ w =
      PowerSeries.map τ c * PowerSeries.map τ u * PowerSeries.map τ v := by
  simpa only [map_mul] using
    congrArg (PowerSeries.map τ) (cmSeries_reflect_cleared σ h)

theorem cmSeries_reflect_cancel (σ : K →+* E)
    {a b c d t : PowerSeries K} (ht : t ≠ 0)
    (h : PowerSeries.map σ a * PowerSeries.map σ b * PowerSeries.map σ t =
      PowerSeries.map σ c * PowerSeries.map σ d * PowerSeries.map σ t) :
    a * b = c * d := by
  apply mul_right_cancel₀ ht
  apply cmSeries_reflect σ
  simpa only [map_mul] using h

end Q484.JointCrystal
