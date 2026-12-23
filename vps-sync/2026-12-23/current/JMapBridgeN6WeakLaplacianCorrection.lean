import JMapBridgeN6LaplacianBKBound
import JMapBridgeN6LaplacianPairing
import JMapBridgeN6AdjointRangeCorrection

namespace Q484.Projection
open scoped InnerProductSpace

/-- N6Kodaira 在 N6DirectCorrectionJet 选择修正算子时调用 n6WeakLaplacianCorrection。
以原光滑核心微分、伴随及两完备化落实 D、A、ιH、ιU，以实际交换律、
分部积分与曲率下界消去 comm、adj、curvature 和 c、M 的正性。
余项对所有核心拉普拉斯测试为零，仍须由实际正则性和代数化辨认截面。 -/
theorem n6WeakLaplacianCorrection {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ) :
    ∃ T : H →L[ℝ] U, ∀ u : E,
      let du := n6CoreForm ιH (fun i => D i u)
      ‖T du‖ ≤ (Real.sqrt (c * (M : ℝ)))⁻¹ * ‖du‖ ∧
      (∀ v : E, ⟪ιU u - T du, ιU (∑ i, A i (D i v))⟫_ℝ = 0) ∧
      ⟪ιU u - T du, T du⟫_ℝ = 0 := by
  obtain ⟨d,L,hd,hL,green,_⟩ := Q484.PackSeven.n6LaplacianPairing D A ιH ιU adj
  let C := (Real.sqrt (c * (M : ℝ)))⁻¹
  have bound (u : E) : ‖d u‖ ≤ C * ‖L u‖ := by
    rw [hd u, hL u]
    exact n6LaplacianBKBound D A ιH ιU comm c M hc hM adj curvature u
  obtain ⟨T,hT,orth⟩ := n6AdjointRangeCorrection ιU d L C
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) bound green
  refine ⟨T, ?_⟩
  intro u du
  have he : du = d u := (hd u).symm
  rw [he]
  refine ⟨T.le_of_opNorm_le hT (d u), ?_, (orth u).2⟩
  intro v
  rw [← hL v]
  exact (orth u).1 v

#print axioms n6WeakLaplacianCorrection
end Q484.Projection
