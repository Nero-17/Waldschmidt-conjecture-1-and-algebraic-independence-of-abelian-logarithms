import Q484.HeightGrid.HExp
namespace Q484.HeightGrid
open PowerSeries

theorem recovery144_divide {K : Type*} [NormedField K] [IsUltrametricDist K]
    (U V : PowerSeries K) (hu : constantCoeff U = 1) (hv : constantCoeff V = 1)
    {A : ℝ} (ha : 0 ≤ A) (bu : ∀ n, ‖coeff n U‖ ≤ A ^ n)
    (bv : ∀ n, ‖coeff n V‖ ≤ A ^ n) :
    ∃ W : PowerSeries K, W * (X * V) = X * U ∧
      (∀ Y : PowerSeries K, Y * (X * V) = X * U → Y = W) ∧
      constantCoeff W = 1 ∧ (∀ n, ‖coeff n W‖ ≤ A ^ n) ∧
      ∀ n, ‖coeff n W⁻¹‖ ≤ A ^ n := by
  have hn : constantCoeff V ≠ 0 := by rw [hv]; exact one_ne_zero
  have hvn : V ≠ 0 := by
    intro he
    apply hn; rw [he,map_zero]
  have he : (U * V⁻¹) * (X * V) = X * U := by
    calc
      _ = X * U * (V * V⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel V hn,mul_one]
  have hc : constantCoeff (U * V⁻¹) = 1 := by
    rw [map_mul,hu,PowerSeries.constantCoeff_inv,hv,inv_one,one_mul]
  have hb := hSeries_mul_bound bu (hSeries_inv_bound hv bv ha) ha
  refine ⟨U * V⁻¹,he,?_,hc,hb,hSeries_inv_bound hc hb ha⟩
  intro Y hy
  exact mul_right_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero hvn) (hy.trans he.symm)
end Q484.HeightGrid
