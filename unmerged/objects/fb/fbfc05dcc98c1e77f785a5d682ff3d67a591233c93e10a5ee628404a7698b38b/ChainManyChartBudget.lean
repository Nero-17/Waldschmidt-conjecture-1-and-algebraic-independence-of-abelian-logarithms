import Q484.HeightComplex.FrameManyGrid
import Q484.HeightComplex.ChartBudget

namespace Q484.Height
open ComplexFactor MvPolynomial MarkedProjection Q484.CompareFull
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem hpManyChartBudget {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    {n m M : ℕ} {C W L U : ℝ}
    (E : I → EllipticChart K) (A : FrameForms K n) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (w : BoundedFrequency n m) (x : Fin n → ℂ)
    (hL : modeLinearCost P₀ (fun i => (E i).q i) ≤ C) (hT : (modeToricCount K : ℝ) ≤ C)
    (hW : 1 ≤ W) (hv : ∀ j, ‖A.manyChart E x j‖ ≤ W)
    (hx : ‖A.x x‖ ≤ L) (hb : ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ L)
    (hM : 8 * (m : ℝ) * C * L ≤ (M : ℝ))
    (hU : Real.exp ((m : ℝ) * C * (L + Real.log W)) ≤ U) :
    let P := markedLinear (modeCoeff P₀ w (e none)) (modeB P₀ w e) (modeH w e) (fun i => (E i).q i)
    let Y := markedToric (modeH w e)
    8 * ‖eval (A.manyChart E x) P‖ ≤ (M : ℝ) ∧
      ‖eval (A.manyChart E x) Y‖ ≤ U ∧ ‖Complex.exp (eval (A.manyChart E x) P)‖ ≤ U := by
  intro P Y
  have hC := (Nat.cast_nonneg (α := ℝ) (modeToricCount K)).trans hT
  have hl := (norm_nonneg _).trans hx
  have hp : ‖eval (A.manyChart E x) P‖ ≤ (m : ℝ) * C * L :=
    (markedLinear_eval_bound (modeCoeff P₀ w (e none)) (modeB P₀ w e) (modeH w e)
      (fun i => (E i).q i) (A.manyChart E x) (L := L) hx hb).trans (mul_le_mul_of_nonneg_right
        ((modeLinearBudget P₀ e w (fun i => (E i).q i)).trans (mul_le_mul_of_nonneg_left hL
          (Nat.cast_nonneg m))) hl)
  refine ⟨(mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)).trans ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using hM
  · refine (markedToric_eval_bound e w (A.manyChart E x) hW hv).trans (le_trans ?_ hU)
    have hw := zero_lt_one.trans_le hW
    calc
      W ^ (m * modeToricCount K) =
          Real.exp (((m * modeToricCount K : ℕ) : ℝ) * Real.log W) := by
        rw [Real.exp_nat_mul, Real.exp_log hw]
      _ ≤ _ := by
        rw [Nat.cast_mul, Real.exp_le_exp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg m))
          (le_add_of_nonneg_left hl) (Real.log_nonneg hW) (by positivity)
  · rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (((Complex.re_le_norm _).trans hp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.log_nonneg hW))
        (by positivity)))).trans hU

#print axioms hpManyChartBudget
end
end Q484.Height


