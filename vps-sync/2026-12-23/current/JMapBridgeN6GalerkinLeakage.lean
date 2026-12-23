import Mathlib

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira 在 N6WeakHarmonicJet 的移位离散残差估计处调用。
以原核心 E、完备化 U、嵌入 ι 及由 D、A 构成的算子 L 代入。
实际试验空间 V 和输入 x 须由离散化给出，求得 w 后以弱方程消去
orth，并以收缩估计和 L w 的空间逼近消去 contract、approx、q。
此处不构造离散解，也不预设最终残差界。 -/
theorem n6GalerkinLeakage {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ι : E →ₗᵢ[ℝ] U) (L : E →ₗ[ℝ] U) (V : Submodule ℝ E)
    (x w : E) (hx : x ∈ V) (hw : w ∈ V) :
    let r := ι x - (ι w + L w)
    (∀ v ∈ V, ⟪r, ι v⟫_ℝ = 0) →
    (∀ z ∈ V, ‖r‖ ≤ ‖L w - ι z‖) ∧
    ∀ q : ℝ, 0 ≤ q → ‖ι w‖ ≤ ‖ι x‖ →
      (∃ z ∈ V, ‖L w - ι z‖ ≤ q * ‖ι w‖) → ‖r‖ ≤ q * ‖ι x‖ := by
  intro r orth
  have best (z : E) (hz : z ∈ V) : ‖r‖ ≤ ‖L w - ι z‖ := by
    have horth := orth (x - w - z) (V.sub_mem (V.sub_mem hx hw) hz)
    have eq : r - ι (x - w - z) = -(L w - ι z) := by
      unfold r
      rw [map_sub, map_sub]
      abel
    have pyth := norm_sub_sq_real r (ι (x - w - z))
    rw [eq, norm_neg, horth, mul_zero, sub_zero] at pyth
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq pyth.symm)
  refine ⟨best,?_⟩
  intro q hq contract approx
  obtain ⟨z,hz,bound⟩ := approx
  exact (best z hz).trans (bound.trans (mul_le_mul_of_nonneg_left contract hq))

#print axioms n6GalerkinLeakage
end Q484.Projection
