import JMapBridgeN6BlockGeneratorDensity
import JMapBridgeN6FiniteBlockMoments

namespace Q484.PackSeven

/- N6Kodaira，TeX 842–881。在 n6MomentCellJet 的 denseU 后调用
n6BlockMomentInputs，以实际核心 E、完备化 Uc、ιU 和 denseU 实例化，
取 P = ∑ i, (Ac i).comp (Dc i)。把返回的 G、稠密性和逐元矩界
依次代入 gens、gen、growth。父项须构造真实几何块 V，证明每块
有限维 finite、对同一 P 不变 stable 及核心范数逼近 approx。
局部代表 reps 和采样行列式 det 另由原构造给出，回接时重验。 -/
theorem n6BlockMomentInputs {E U κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (denseU : DenseRange ιU)
    (P : E →ₗ[ℝ] E) (V : κ → Submodule ℝ E)
    (finite : ∀ i, FiniteDimensional ℝ (V i))
    (stable : ∀ i, ∀ v ∈ V i, P v ∈ V i)
    (approx : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ i, ∃ v ∈ V i, ‖x - v‖ < ε) :
    ∃ G : Set E, Dense (Submodule.span ℝ (ιU '' G) : Set U) ∧
      ∀ v ∈ G, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
        ∀ k : ℕ, ‖(P ^ k) v‖ ≤ C * R ^ k := by
  refine ⟨⋃ i, (V i : Set E), (n6BlockGeneratorDensity ιU denseU V approx).2, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  letI : FiniteDimensional ℝ (V i) := finite i
  obtain ⟨R, hR, bound⟩ := n6FiniteBlockMoments P (V i) (stable i)
  exact ⟨‖v‖, R, norm_nonneg v, hR, bound v hi⟩

#print axioms n6BlockMomentInputs
end Q484.PackSeven
