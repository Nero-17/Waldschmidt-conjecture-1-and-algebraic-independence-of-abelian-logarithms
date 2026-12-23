import JMapBridgeN6CreationFiltration
import JMapBridgeN6CreationLowering
import JMapBridgeN6CreationTotal

namespace Q484.PackSeven
open Q484.Projection

/- N6Kodaira 854–859 在 n6BlockHarmonicJet 取 Idx = ℕ，
blocks = n6CreationLayer A B，依次回填 finite、stable、approx。
同一光滑核心须落实 D、A、有限维初始截面空间 B 和 kill；
由实际交换式消去 G、comm，证明升算子词的张成稠密 total。
曲率、伴随及 closedSec 的几何识别仍由父项提供。 -/
theorem n6CreationBlocks {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E) (B : Submodule ℝ E) [FiniteDimensional ℝ B]
    (G : I → I → ℝ)
    (kill : ∀ j, ∀ x ∈ B, D j x = 0)
    (comm : ∀ j i x, D j (A i x) = A i (D j x) + G j i • x)
    (total : Dense (↑(Submodule.span ℝ {y : E | ∃ (l : List I) (v : E),
      v ∈ B ∧ l.foldr (fun i z => A i z) v = y}) : Set E)) :
    let V := n6CreationLayer A B
    (∀ n, FiniteDimensional ℝ (V n)) ∧
    (∀ n, ∀ v ∈ V n, (∑ j, (A j).comp (D j) : E →ₗ[ℝ] E) v ∈ V n) ∧
    (∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ v ∈ V n, ‖x - v‖ < ε) := by
  intro V
  have mono : Monotone V := n6CreationLayer_mono A B
  have raise : ∀ i n, ∀ v ∈ V n, A i v ∈ V (n+1) :=
    fun i n _ hv => n6CreationLayer_raise A B i n hv
  have lower := n6CreationLowering D A G V mono (n6CreationLayer_succ A B) kill comm
  exact ⟨n6CreationLayer_finite A B, lower.2, n6CreationTotal A V mono raise total⟩

#print axioms n6CreationBlocks
end Q484.PackSeven
