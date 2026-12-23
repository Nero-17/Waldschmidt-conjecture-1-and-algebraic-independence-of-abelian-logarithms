import JMapBridgeN6CoreTripleNorm

namespace Q484.Projection
open Filter Topology

/- N6Kodaira: use ε below for hε and decay in n6RegularizedJetOperator.
For defect, pair the difference with y and use Cauchy–Schwarz after the
core adjunction and the representation of Tsm by Rsm. Substitute the
actual D, ιH, ιU, Tsm and Q. The smoothing construction must discharge
action, component and the nonnegativity and decay of its common δ. -/
theorem n6AdjointCommutatorBound {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (Tsm : ℕ → H →L[ℝ] H) (Q : ℕ → E → E)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (decay : Tendsto δ atTop (𝓝 0))
    (action : ∀ k u, ContinuousLinearMap.adjoint (Tsm k)
      (n6CoreForm ιH (fun i => D i u)) = n6CoreForm ιH (fun i => Q k (D i u)))
    (component : ∀ k u i, ‖Q k (D i u) - D i (Q k u)‖ ≤ δ k * ‖u‖) :
    let ε := fun k => Real.sqrt (Fintype.card I : ℝ) * δ k
    (∀ k, 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ k u, ‖ContinuousLinearMap.adjoint (Tsm k) (n6CoreForm ιH (fun i => D i u)) -
      n6CoreForm ιH (fun i => D i (Q k u))‖ ≤ ε k * ‖ιU u‖ := by
  intro ε
  have pos (k) : 0 ≤ ε k := mul_nonneg (Real.sqrt_nonneg _) (hδ k)
  refine ⟨pos, ?_, ?_⟩
  · simpa only [mul_zero] using decay.const_mul (Real.sqrt (Fintype.card I : ℝ))
  intro k u
  rw [action k u, ιU.norm_map]
  apply le_of_sq_le_sq _ (mul_nonneg (pos k) (norm_nonneg u))
  unfold n6CoreForm
  rw [← map_sub, ιH.norm_map, PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖Q k (D i u) - D i (Q k u)‖ ^ 2) ≤ (ε k * ‖u‖)^2
  calc
    _ ≤ ∑ _i : I, (δ k * ‖u‖)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (component k u i) 2
    _ = (ε k * ‖u‖)^2 := by
      unfold ε
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
        mul_pow (Real.sqrt _) _ 2, Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card I by positivity)]

#print axioms n6AdjointCommutatorBound
end Q484.Projection
