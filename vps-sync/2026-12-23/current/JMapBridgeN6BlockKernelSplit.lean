import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira，TeX 854。N6BlockChartJet 消去弱余项在每个试验块上的
配对时，代入实际核心 E、拉普拉斯算子 P 和有限维块 V，以核心伴随
证明 symm，以实际块构造证明 stable。将像项 P y 送入弱方程。
核项 w 的闭截面代表与这些块的稠密性仍须几何输入证明。 -/
theorem n6BlockKernelSplit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (symm : P.IsSymmetric)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (stable : ∀ x ∈ V, P x ∈ V) :
    ∀ v ∈ V, ∃ w ∈ V, ∃ y ∈ V, P w = 0 ∧ v = w + P y ∧ ⟪w, P y⟫_ℝ = 0 := by
  intro v hv
  let T : V →ₗ[ℝ] V := P.restrict stable
  obtain ⟨u,hu,w,hw,split⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := LinearMap.range T) (⟨v,hv⟩ : V)
  obtain ⟨y,rfl⟩ := hu
  have van : P (w : E) = 0 := by
    have h : ⟪P (P (w : E)), (w : E)⟫_ℝ = 0 :=
      hw (T (T w)) ⟨T w,rfl⟩
    rw [symm (P (w : E)) (w : E)] at h
    exact inner_self_eq_zero.mp h
  refine ⟨w,w.property,y,y.property,van,?_,?_⟩
  · rw [add_comm] at split
    exact congrArg (fun t : V => (t : E)) split
  · rw [← symm (w : E) (y : E), van, inner_zero_left]

#print axioms n6BlockKernelSplit
end Q484.Projection
