import JMapBridgeN6BoundedRangeFactor
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira 在 n6DirectSpectralJet 转入 n6DirectCorrectionJet 的 direct 处，
以同一核心 ιU、核心微分 d 和弱拉普拉斯 L 调用 n6AdjointRangeCorrection。
由分部积分消去 green，由曲率估计消去 bound，取 C 为原逆平方根常数。
由此得到修正与弱调和余项，无须谱基和增长参数。余项的实际截面表示仍须回填。 -/
theorem n6AdjointRangeCorrection {E H U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (ι : E →ₗᵢ[ℝ] U) (d : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] U)
    (C : ℝ) (hC : 0 ≤ C) (bound : ∀ u, ‖d u‖ ≤ C * ‖L u‖)
    (green : ∀ u v, ⟪d u, d v⟫_ℝ = ⟪ι u, L v⟫_ℝ) :
    ∃ T : H →L[ℝ] U, ‖T‖ ≤ C ∧ ∀ u,
      (∀ v, ⟪ι u - T (d u), L v⟫_ℝ = 0) ∧
      ⟪ι u - T (d u), T (d u)⟫_ℝ = 0 := by
  obtain ⟨A, hA, hn⟩ := n6BoundedRangeFactor L d C hC bound
  let K := (LinearMap.range L).topologicalClosure
  let B : U →L[ℝ] H := A.comp (K.subtypeL.comp K.orthogonalProjectionOnto)
  have hb (v : E) : B (L v) = d v := by
    let x : K := ⟨L v, (LinearMap.range L).le_topologicalClosure
      (LinearMap.mem_range_self L v)⟩
    change A (K.orthogonalProjectionOnto (x : U) : U) = d v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) x]
    exact hA v
  have bn : ‖B‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro y
    exact (A.le_of_opNorm_le hn (K.orthogonalProjectionOnto y : U)).trans
      (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le y) hC)
  refine ⟨ContinuousLinearMap.adjoint B, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact bn
  intro u
  let r := ι u - ContinuousLinearMap.adjoint B (d u)
  have orth (v : E) : ⟪r, L v⟫_ℝ = 0 := by
    unfold r
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hb, green, sub_self]
  refine ⟨orth, ?_⟩
  have zero : K.orthogonalProjectionOnto r = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal']
    have sub : (LinearMap.range L : Set U) ⊆ {x : U | ⟪r, x⟫_ℝ = 0} := by
      rintro _ ⟨v, rfl⟩
      exact orth v
    exact fun x hx => closure_minimal sub
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hx
  change ⟪r, ContinuousLinearMap.adjoint B (d u)⟫_ℝ = 0
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [B, ContinuousLinearMap.comp_apply, zero, map_zero, inner_zero_left]

#print axioms n6AdjointRangeCorrection
end Q484.Projection
