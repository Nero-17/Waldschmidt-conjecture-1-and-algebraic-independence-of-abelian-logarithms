import JMapBridgeN6CoreGraphClosure
import JMapBridgeN6CoreGeometricOperator

namespace Q484.Projection
open Filter Topology

theorem n6UniformCoreLimit {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : F →ₗ[ℝ] E) (dense : DenseRange ι)
    (T : ℕ → E →L[ℝ] E) (C : ℝ) (bound : ∀ n, ‖T n‖ ≤ C)
    (core : ∀ u, Tendsto (fun n => T n (ι u)) atTop (𝓝 (ι u))) :
    ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x) := by
  intro x
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  have hp : 0 < C + 1 := by positivity
  obtain ⟨u,hu⟩ := dense.exists_dist_lt x (show 0 < ε / 2 / (C+1) by positivity)
  have hsmall := (lt_div_iff₀ hp).mp hu
  filter_upwards [Metric.tendsto_nhds.mp (core u) (ε/2) (by positivity)] with n hn
  have hT := ((T n).dist_le_opNorm x (ι u)).trans
    (mul_le_mul_of_nonneg_right (bound n) dist_nonneg)
  refine lt_of_le_of_lt (dist_triangle4 (T n x) (T n (ι u)) (ι u) x) ?_
  rw [dist_comm (ι u) x]
  linarith only [hT,hn,hsmall]

/- N6Kodaira 在图闭包平滑论证的 formLim、sectionLim 两处调用下式，
   再将所得极限用于 n6CoreGeometricOperator 所需的核心逼近。
   以实际完备化给出 denseH、denseU，取真实平滑 R、B 及其形式算子 T；
   用 n6GraphFormMap 的定义验证 repr，用统一 L² 估计消去 boundH、boundU，
   用光滑核心上的逼近消去 coreH、coreU。 -/
theorem n6UniformFormSectionLimit {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (denseH : DenseRange ιH) (denseU : DenseRange ιU)
    (R : ℕ → H → I → E) (T : ℕ → H →L[ℝ] H) (B : ℕ → U →L[ℝ] U)
    (repr : ∀ n y, T n y = n6GraphFormMap ιH (R n y))
    (CH CU : ℝ) (boundH : ∀ n, ‖T n‖ ≤ CH) (boundU : ∀ n, ‖B n‖ ≤ CU)
    (coreH : ∀ v, Tendsto (fun n => n6CoreForm ιH (R n (ιH v))) atTop (𝓝 (ιH v)))
    (coreU : ∀ u, Tendsto (fun n => B n (ιU u)) atTop (𝓝 (ιU u))) :
    (∀ y, Tendsto (fun n => n6CoreForm ιH (R n y)) atTop (𝓝 y)) ∧
    (∀ z, Tendsto (fun n => B n z) atTop (𝓝 z)) := by
  have eq (y : H) : (fun n => T n y) = (fun n => n6CoreForm ιH (R n y)) :=
    funext fun n => repr n y
  have core : ∀ v, Tendsto (fun n => T n (ιH v)) atTop (𝓝 (ιH v)) := by
    intro v
    rw [eq]
    exact coreH v
  refine ⟨?_,n6UniformCoreLimit ιU.toLinearMap denseU B CU boundU coreU⟩
  intro y
  rw [← eq y]
  exact n6UniformCoreLimit ιH.toLinearMap denseH T CH boundH core y

#print axioms n6UniformCoreLimit
#print axioms n6UniformFormSectionLimit
end Q484.Projection
