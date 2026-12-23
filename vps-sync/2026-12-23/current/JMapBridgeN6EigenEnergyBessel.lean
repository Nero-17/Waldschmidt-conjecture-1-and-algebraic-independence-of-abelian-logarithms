import JMapBridgeN6RellichApproximation

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira 在 n6RellichApproximation 的有限维谱截断误差估计处调用
   n6EigenEnergyBessel。以同一核心嵌入和导数代入 ι、d，以真实谱基、
   光滑原像和能量恒等式消去 b、e、he、μ、hμ、energy。
   下方余项是 ‖d v - d u‖²。回接时还须用截断外特征值的下界
   控制 U 中的尾项并给出有限维像；这里不要求零特征值可逆。 -/
theorem n6EigenEnergyBessel
    {U E H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (d : E →ₗ[ℝ] H) (ι : E →ₗᵢ[ℝ] U)
    (b : HilbertBasis ℕ ℝ U) (e : ℕ → E) (he : ∀ n, ι (e n) = b n)
    (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (energy : ∀ n u, ⟪d (e n), d u⟫_ℝ = μ n * ⟪b n, ι u⟫_ℝ)
    (u : E) :
    Summable (fun n => μ n * ‖⟪b n, ι u⟫_ℝ‖ ^ 2) ∧
    (∑' n, μ n * ‖⟪b n, ι u⟫_ℝ‖ ^ 2) ≤ ‖d u‖ ^ 2 := by
  let c := fun n => ⟪b n, ι u⟫_ℝ
  let a := fun n => μ n * ‖c n‖ ^ 2
  have pos : 0 ≤ a := fun n => mul_nonneg (hμ n) (sq_nonneg _)
  have bound (s : Finset ℕ) : ∑ n ∈ s, a n ≤ ‖d u‖ ^ 2 := by
    let v := ∑ n ∈ s, c n • e n
    have coeff (n : ℕ) (hn : n ∈ s) : ⟪b n, ι v⟫_ℝ = c n := by
      simp [v, map_sum, inner_sum, inner_smul_right, he,
        orthonormal_iff_ite.mp b.orthonormal, hn]
    have pair (x : E) (hx : ∀ n ∈ s, ⟪b n, ι x⟫_ℝ = c n) :
        ⟪d v, d x⟫_ℝ = ∑ n ∈ s, a n := by
      unfold v
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl ?_
      intro n hn
      change ⟪d (c n • e n), d x⟫_ℝ = μ n * ‖c n‖ ^ 2
      rw [map_smul, real_inner_smul_left, energy, hx n hn, Real.norm_eq_abs, sq_abs]
      ring
    have hv := pair v coeff
    rw [real_inner_self_eq_norm_sq] at hv
    have rem := sq_nonneg ‖d v - d u‖
    rw [norm_sub_sq_real, hv, pair u (fun _ _ => rfl)] at rem
    linarith only [rem]
  have hs := summable_of_sum_le pos bound
  exact ⟨hs,hs.tsum_le_of_sum_le bound⟩

#print axioms n6EigenEnergyBessel
end Q484.PackSeven
