import Mathlib

namespace Q484.Projection
open Filter Topology
open scoped InnerProductSpace

/- N6Kodaira 在 TeX 854–859 的核识别处调用 n6ResolventWeakLimit。
父卡须用核心嵌入 ιU、核心导数 n6CoreForm ιH (fun i => D i u) 及
实际拉普拉斯像落实 ι、d、L，以分部积分落实 pair，并证明 ι+L 的像稠密
与 x 对 L 像的正交性。将同一 u 的两个极限传给 n6WeakKernelLimit，
后续截面空间闭性、伴随像稠密性及代表识别仍待几何输入。 -/
theorem n6ResolventWeakLimit {E U H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : E →ₗᵢ[ℝ] U) (d : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] U)
    (pair : ∀ u v, ⟪d u, d v⟫_ℝ = ⟪ι u, L v⟫_ℝ)
    (dense : DenseRange (fun u => ι u + L u)) :
    ∀ x : U, (∀ v, ⟪x, L v⟫_ℝ = 0) →
      ∃ u : ℕ → E, Tendsto (fun n => ι (u n)) atTop (𝓝 x) ∧
        Tendsto (fun n => d (u n)) atTop (𝓝 0) := by
  intro x hx
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.mp (dense x)
  have pre : ∀ n, ∃ v, ι v + L v = y n := fun n => hy n
  choose u hu using pre
  have est (n : ℕ) :
      ‖y n - x‖ ^ 2 = ‖ι (u n) - x‖ ^ 2 + 2 * ‖d (u n)‖ ^ 2 + ‖L (u n)‖ ^ 2 := by
    rw [← hu n, show ι (u n) + L (u n) - x = ι (u n) - x + L (u n) by abel,
      norm_add_sq_real, inner_sub_left, hx, sub_zero, ← pair, real_inner_self_eq_norm_sq]
  have err := tendsto_iff_norm_sub_tendsto_zero.mp lim
  refine ⟨u, tendsto_iff_norm_sub_tendsto_zero.mpr ?_,
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) err
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [est n]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) err
    rw [sub_zero]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [est n]
    nlinarith [sq_nonneg ‖ι (u n) - x‖, sq_nonneg ‖d (u n)‖, sq_nonneg ‖L (u n)‖]

#print axioms n6ResolventWeakLimit
end Q484.Projection
