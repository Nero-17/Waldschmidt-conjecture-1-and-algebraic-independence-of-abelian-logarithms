import JMapBridgeN6ChartRadialMajorant

namespace Q484.PackSeven
open MvPolynomial
open scoped NNReal

variable {X : Type*} {g n : ℕ} {η δ : ℝ} {T : ℝ≥0}

theorem n6OuterChartDistance (normH : (Fin g → ℂ) → ℝ)
    (lip : LipschitzWith T normH) (center : X → Fin g → ℂ) (den : X → ℂ)
    (hnorm : ∀ y, normH (center y) = ‖den y‖)
    (y₀ : X) (margin : 4 * η + (T : ℝ) * δ ≤ ‖den y₀‖) :
    ∀ y, dist (center y) (center y₀) ≤ δ → 4 * η ≤ ‖den y‖ := by
  intro y hy
  have hd := (lip.dist_le_mul (center y₀) (center y)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans hy) T.property)
  rw [Real.dist_eq, hnorm, hnorm] at hd
  linarith only [margin, (le_abs_self _).trans hd]

/- N6Mean 在 n6MeanFactoredJetOperator 的 outside 参数处调用
   n6OuterChartMargin。沿用同一 normH、center、den、t、rad 和 η。
   由实际图表给出坐标多项式 W、中心值 hzero 和环面求值 hchart，
   由中心余量和去常数项的系数预算分别消去 margin 和 mass。 -/
theorem n6OuterChartMargin (normH : (Fin g → ℂ) → ℝ)
    (lip : LipschitzWith T normH) (center : X → Fin g → ℂ) (den : X → ℂ)
    (hnorm : ∀ y, normH (center y) = ‖den y‖)
    (y₀ : X) (margin : 4 * η + (T : ℝ) * δ ≤ ‖den y₀‖)
    (t : (Fin n → ℂ) → X) (W : Fin g → MvPolynomial (Fin n) ℂ)
    (rad : ℝ) (hr : 0 ≤ rad) (hδ : 0 ≤ δ)
    (hzero : ∀ l, center y₀ l = eval (0 : Fin n → ℂ) (W l))
    (hchart : ∀ x, (∀ i, ‖x i‖ = 1) → ∀ l,
      center (t x) l = eval (fun i => (rad : ℂ) * x i) (W l))
    (mass : ∀ l, n6RadialMass (W l - C (constantCoeff (W l))) rad ≤ δ) :
    ∀ x, (∀ i, ‖x i‖ = 1) → 4 * η ≤ ‖den (t x)‖ := by
  intro x hx
  apply n6OuterChartDistance normH lip center den hnorm y₀ margin
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hδ).mpr ?_
  intro l
  have scaled (i : Fin n) : ‖(rad : ℂ) * x i‖ ≤ rad := by
    rw [norm_mul, hx i, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have bound := (n6EvalRadialMass (W l - C (constantCoeff (W l))) rad
    (fun i => (rad : ℂ) * x i) scaled).trans (mass l)
  rw [Pi.sub_apply, hchart x hx l, hzero l, MvPolynomial.eval_zero]
  simpa only [map_sub, MvPolynomial.eval_C] using bound

#print axioms n6OuterChartDistance
#print axioms n6OuterChartMargin
end Q484.PackSeven
