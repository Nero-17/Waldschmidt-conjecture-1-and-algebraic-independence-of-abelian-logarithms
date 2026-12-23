import JMapBridgeN6CoreTripleNorm
import Mathlib.Analysis.Normed.Operator.Extend

namespace Q484.Projection
open Filter Topology

/-- N6Kodaira 在 n6CompactSmoothingOperator 的 Tsm、boundH、coreH 处调用。
以实际标量平滑消去 Q、bound、approx，以形式完备化消去 ιH、dense。
有限秩不参与范数和核心收敛的证明。全空间的 Rsm 及其 repr 仍须由平滑像给出。 -/
theorem n6FiniteSmoothingForms {I E H : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (dense : DenseRange ιH)
    (Q : ℕ → E →ₗ[ℝ] E) (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ k u, ‖Q k u‖ ≤ C * ‖u‖)
    (approx : ∀ u, Tendsto (fun k => Q k u) atTop (𝓝 u)) :
    ∃ T : ℕ → H →L[ℝ] H, (∀ k, ‖T k‖ ≤ C) ∧
      (∀ k v, T k (ιH v) = n6CoreForm ιH (fun i => Q k (v i))) ∧
      (∀ v, Tendsto (fun k => T k (ιH v)) atTop (𝓝 (ιH v))) ∧
      ∀ R : ℕ → H → I → E, (∀ k y, T k y = n6CoreForm ιH (R k y)) →
        ∀ v, Tendsto (fun k => n6CoreForm ιH (R k (ιH v))) atTop (𝓝 (ιH v)) := by
  let L : ℕ → PiLp 2 (fun _ : I => E) →ₗ[ℝ] PiLp 2 (fun _ : I => E) :=
    fun k => {
      toFun := fun v => WithLp.toLp 2 (fun i => Q k (v i))
      map_add' := by
        intro v w
        ext i
        exact map_add (Q k) (v i) (w i)
      map_smul' := by
        intro a v
        ext i
        exact map_smul (Q k) a (v i) }
  let e := ιH.toLinearMap
  let F := fun k => e.comp (L k)
  have hd : DenseRange e := dense
  have hb (k : ℕ) (v : PiLp 2 (fun _ : I => E)) : ‖F k v‖ ≤ C * ‖e v‖ := by
    change ‖ιH (L k v)‖ ≤ C * ‖ιH v‖
    rw [ιH.norm_map, ιH.norm_map]
    apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ‖Q k (v i)‖ ^ 2 ≤ C ^ 2 * ‖v i‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound k (v i)) 2
  let T := fun k => (F k).extendOfNorm e
  have act (k : ℕ) (v : PiLp 2 (fun _ : I => E)) :
      T k (ιH v) = n6CoreForm ιH (fun i => Q k (v i)) :=
    LinearMap.extendOfNorm_eq (f := F k) hd ⟨C, hb k⟩ v
  have conv (v : PiLp 2 (fun _ : I => E)) :
      Tendsto (fun k => T k (ιH v)) atTop (𝓝 (ιH v)) := by
    have hv : Tendsto (fun k i => Q k (v i)) atTop (𝓝 (fun i => v i)) :=
      tendsto_pi_nhds.mpr fun i => approx (v i)
    simp only [act]
    exact ((ιH.continuous.comp (PiLp.continuous_toLp 2 (fun _ : I => E))).tendsto _).comp hv
  refine ⟨T, fun k => LinearMap.opNorm_extendOfNorm_le hd hC (hb k), act, conv, ?_⟩
  intro R repr v
  simpa only [repr] using conv v

#print axioms n6FiniteSmoothingForms
end Q484.Projection
