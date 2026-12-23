import JMapBridgeN6CoreGraphClosure

namespace Q484.Projection
open Filter
open scoped InnerProductSpace Topology

/- N6Kodaira 第 842–881 行，在 n6CoreGraphClosure 的联合图稠密性步骤调用。
用实际光滑核、嵌入与微分算子实例化 E、ιH、ιU、D、A。由 n6GraphAdjoint
取回 weak，由实际平滑算子的对偶性、交换子估计及其衰减给出 dual、comm、
hε 和 decay。B n z 到 z 的逼近及另两个图分量仍须由原平滑构造证明。 -/
theorem n6WeakAdjointDefect {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (dense : DenseRange ιU) (y : H) (z : U)
    (weak : ∀ u : E, ⟪y, n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z, ιU u⟫_ℝ)
    (Q : ℕ → E → E) (R : ℕ → H → I → E) (B : ℕ → U → U)
    (dual : ∀ n u, ⟪B n z, ιU u⟫_ℝ = ⟪z, ιU (Q n u)⟫_ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (decay : Tendsto ε atTop (𝓝 0))
    (comm : ∀ n u, |⟪n6CoreAdj A ιU (R n y), ιU u⟫_ℝ -
      ⟪y, n6CoreForm ιH (fun i => D i (Q n u))⟫_ℝ| ≤ ε n * ‖y‖ * ‖ιU u‖) :
    (∀ n, ‖n6CoreAdj A ιU (R n y) - B n z‖ ≤ ε n * ‖y‖) ∧
    Tendsto (fun n => ‖n6CoreAdj A ιU (R n y) - B n z‖) atTop (𝓝 0) := by
  have bound (n : ℕ) : ‖n6CoreAdj A ιU (R n y) - B n z‖ ≤ ε n * ‖y‖ := by
    let e := n6CoreAdj A ιU (R n y) - B n z
    have closed : IsClosed {v : U | |⟪e,v⟫_ℝ| ≤ ε n * ‖y‖ * ‖v‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have sub : Set.range ιU ⊆ {v : U | |⟪e,v⟫_ℝ| ≤ ε n * ‖y‖ * ‖v‖} := by
      rintro _ ⟨u,rfl⟩
      change |⟪e, ιU u⟫_ℝ| ≤ ε n * ‖y‖ * ‖ιU u‖
      unfold e
      rw [inner_sub_left, dual, ← weak]
      exact comm n u
    have extend (v : U) : |⟪e,v⟫_ℝ| ≤ ε n * ‖y‖ * ‖v‖ :=
      closure_minimal sub closed (dense v)
    change ‖e‖ ≤ ε n * ‖y‖
    rcases (norm_nonneg e).eq_or_lt with hz | hp
    · rw [← hz]
      exact mul_nonneg (hε n) (norm_nonneg _)
    · have he := extend e
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at he
      exact le_of_mul_le_mul_right he hp
  have lim : Tendsto (fun n => ε n * ‖y‖) atTop (𝓝 0) := by
    simpa using decay.mul_const ‖y‖
  exact ⟨bound, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) bound⟩

end Q484.Projection
