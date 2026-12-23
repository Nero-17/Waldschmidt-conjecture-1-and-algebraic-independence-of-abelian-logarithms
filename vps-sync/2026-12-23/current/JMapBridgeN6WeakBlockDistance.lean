import Mathlib

namespace Q484.Projection
open scoped InnerProductSpace

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ι : E →ₗᵢ[ℝ] U) (P : E →ₗ[ℝ] E) (x : U)

/- N6Kodaira 在 N6BlockChartJet 的单块分解处用本引理比较距离。
   只需该块的正交性，不要求 w 已在核中。 -/
theorem n6WeakBlockDistance (v w y : E)
    (weak : ⟪x, ι (P y)⟫_ℝ = 0) (split : v = w + P y)
    (orth : ⟪w, P y⟫_ℝ = 0) :
    ‖x - ι w‖ ≤ ‖x - ι v‖ := by
  have h : ⟪x - ι w, ι (P y)⟫_ℝ = 0 := by
    rw [inner_sub_left, weak, ι.inner_map_map, orth, sub_zero]
  have py := norm_sub_sq_real (x - ι w) (ι (P y))
  rw [h, mul_zero, sub_zero] at py
  rw [split, map_add, show x - (ι w + ι (P y)) = x - ι w - ι (P y) by abel]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq py.symm)

/- N6Kodaira 在 N6WeakLaplacianCorrection 到 N6DirectCorrectionJet 的弱余项
   采样处，以真实核心块提供 approx、以弱方程提供 weak，消去核像闭包假设。
   从闭包取得实际截面仍需闭性与截面表示。 -/
theorem n6WeakBlockClosure (dense : DenseRange ι)
    (weak : ∀ y : E, ⟪x, ι (P y)⟫_ℝ = 0)
    (approx : ∀ u : E, ∀ ε : ℝ, 0 < ε → ∃ v w y : E,
      ‖u - v‖ < ε ∧ v = w + P y ∧ ⟪w, P y⟫_ℝ = 0 ∧ P w = 0) :
    x ∈ closure (ι '' (LinearMap.ker P : Set E)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp (dense x) (ε/2) (half_pos hε)
  obtain ⟨v,w,y,hv,split,orth,hw⟩ := approx u (ε/2) (half_pos hε)
  refine ⟨ι w, ⟨w, LinearMap.mem_ker.mpr hw, rfl⟩, ?_⟩
  have huv : dist (ι u) (ι v) < ε/2 := by
    rw [dist_eq_norm, ← map_sub, ι.norm_map]
    exact hv
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (n6WeakBlockDistance ι P x v w y (weak y) split orth) ?_
  rw [← dist_eq_norm]
  exact (dist_triangle x (ι u) (ι v)).trans_lt
    ((add_lt_add hu huv).trans_eq (add_halves ε))

#print axioms n6WeakBlockDistance
#print axioms n6WeakBlockClosure
end Q484.Projection
