import JMapBridgeN6EigenEnergyBessel

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira 在 TeX 854 的直接谱修正估计中调用 n6WeightedSpectrumGap。
   用原核心的 ιU 和 u ↦ n6CoreForm ιH (fun i => Dc i u) 代入 ι 和 d。
   谱分解须给出 b、光滑提升 e、he、特征值 μ、hμ 与能量配对 energy。
   正曲率估计提供 a、ha、gap，去除零模的正交投影给出 orth。
   不需要平滑交换子或预设加权级数的可和性。 -/
theorem n6WeightedSpectrumGap
    {U E H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (d : E →ₗ[ℝ] H) (ι : E →ₗᵢ[ℝ] U)
    (b : HilbertBasis ℕ ℝ U) (e : ℕ → E) (he : ∀ n, ι (e n) = b n)
    (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (energy : ∀ n u, ⟪d (e n), d u⟫_ℝ = μ n * ⟪b n, ι u⟫_ℝ)
    (a : ℝ) (ha : 0 < a) (gap : ∀ n, μ n = 0 ∨ a ≤ μ n)
    (u : E) (orth : ∀ n, μ n = 0 → ⟪b n, ι u⟫_ℝ = 0) :
    ‖ι u‖ ≤ (Real.sqrt a)⁻¹ * ‖d u‖ := by
  obtain ⟨summableEnergy,bound⟩ := n6EigenEnergyBessel d ι b e he μ hμ energy u
  have parseval := b.hasSum_inner_mul_inner (ι u) (ι u)
  rw [real_inner_self_eq_norm_sq] at parseval
  have estimate : a * ‖ι u‖ ^ 2 ≤ ‖d u‖ ^ 2 := by
    refine le_trans (hasSum_le (fun n => ?_) (parseval.mul_left a) summableEnergy.hasSum) bound
    change a * (⟪ι u, b n⟫_ℝ * ⟪b n, ι u⟫_ℝ) ≤ μ n * ‖⟪b n, ι u⟫_ℝ‖ ^ 2
    rw [real_inner_comm (b n) (ι u), ← pow_two, Real.norm_eq_abs, sq_abs]
    rcases gap n with hz | hn
    · simp [orth n hz]
    · exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have root := Real.sqrt_le_sqrt estimate
  rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at root
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.2 ha)).mpr root

#print axioms n6WeightedSpectrumGap
end Q484.PackSeven
