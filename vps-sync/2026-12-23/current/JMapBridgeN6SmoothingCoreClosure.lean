import JMapBridgeN6UniformCoreLimit
import JMapBridgeN6WeakAdjointDefect
import JMapBridgeN6SmoothingGraphDensity

namespace Q484.Projection
open Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 2000000

variable {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

/- N6Kodaira 在 n6CoreGraphClosure 和 n6CoreGeometricOperator 的 dense 调用位
   代入实际核心嵌入、微分算子和平滑族。原构造提供一致界、核心逼近、保闭、
   连续性、对偶性和弱交换子估计。下证消去 formLim、sectionLim 与 defect。 -/
theorem n6SmoothingCoreClosure
    (denseH : DenseRange ιH) (denseU : DenseRange ιU)
    (R : ℕ → H → I → E) (T : ℕ → H →L[ℝ] H) (B : ℕ → U →L[ℝ] U)
    (repr : ∀ n y, T n y = n6GraphFormMap ιH (R n y))
    (CH CU : ℝ) (boundH : ∀ n, ‖T n‖ ≤ CH) (boundU : ∀ n, ‖B n‖ ≤ CU)
    (coreH : ∀ v, Tendsto (fun n => n6CoreForm ιH (R n (ιH v))) atTop (𝓝 (ιH v)))
    (coreU : ∀ u, Tendsto (fun n => B n (ιU u)) atTop (𝓝 (ιU u)))
    (preserves : ∀ n (v : I → E), n6CoreAlt D ιW v = 0 →
      n6CoreAlt D ιW (R n (n6CoreForm ιH v)) = 0)
    (cont : ∀ n, Continuous (fun y => n6CoreAlt D ιW (R n y)))
    (Q : ℕ → E → E)
    (dual : ∀ n z u, ⟪B n z, ιU u⟫_ℝ = ⟪z, ιU (Q n u)⟫_ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (decay : Tendsto ε atTop (𝓝 0))
    (comm : ∀ y ∈ n6GraphK D ιH ιW, ∀ n u,
      |⟪n6CoreAdj A ιU (R n y), ιU u⟫_ℝ -
       ⟪y, n6CoreForm ιH (fun i => D i (Q n u))⟫_ℝ| ≤ ε n * ‖y‖ * ‖ιU u‖) :
    ∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v)) := by
  obtain ⟨forms,sections⟩ := n6UniformFormSectionLimit ιH ιU denseH denseU
    R T B repr CH CU boundH boundU coreH coreU
  refine (n6SmoothingGraphDensity D A ιH ιU ιW R (fun n z => B n z)
    forms sections preserves cont ?_).2
  intro y hy z weak
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (n6WeakAdjointDefect D A ιH ιU denseU y z weak Q R (fun n w => B n w)
      (fun n u => dual n z u) ε hε decay (comm y hy)).2

#print axioms n6SmoothingCoreClosure
end Q484.Projection
