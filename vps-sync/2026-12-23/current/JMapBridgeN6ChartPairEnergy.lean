import JMapBridgeN6InverseChartMeasure
import JMapBridgeN6BallEnergyRestriction
import JMapBridgeN6WeightedBallTriangle

namespace Q484.Arch
open MeasureTheory Metric

/- N6Mean, n6MeanFactoredJetOperator 的两处局部积分估计。
   代入实际体积图 z 与逆图 τ、半径 κ/M 和球的包含关系，用局部标架
   给出 a、P、V 的连续性及两条密度比较。全局能量取截断截面和修正项
   的平方范数，分别由原全局估计消去 hU 和 hV₀。母卡还须识别 P−V 与截面。 -/
theorem n6ChartPairEnergy {X : Type*} [MeasurableSpace X] {g : ℕ}
    (μ : Measure X) (A : Set X) (D : Set (Fin g → ℂ))
    (z : X → Fin g → ℂ) (τ : (Fin g → ℂ) → X)
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hz : Measurable z) (hτ : Measurable τ)
    (hchart : (μ.restrict A).map z = volume.restrict D)
    (hinv : ∀ x ∈ A, τ (z x) = x)
    (c : Fin g → ℂ) (r : ℝ) (hball : closedBall c r ⊆ D)
    (a : (Fin g → ℂ) → ℝ) (P V : (Fin g → ℂ) → ℂ) (M : ℕ)
    (ha : ContinuousOn a (closedBall c r)) (hP : ContinuousOn P (closedBall c r))
    (hV : ContinuousOn V (closedBall c r))
    (Gp Gv : X → ℝ) (ip : Integrable Gp μ) (iv : Integrable Gv μ)
    (np : 0 ≤ᵐ[μ] Gp) (nv : 0 ≤ᵐ[μ] Gv)
    (bp : ∀ᵐ y ∂volume.restrict (closedBall c r), a y ^ (2*M) * ‖P y‖^2 ≤ Gp (τ y))
    (bv : ∀ᵐ y ∂volume.restrict (closedBall c r), a y ^ (2*M) * ‖V y‖^2 ≤ Gv (τ y))
    (U V₀ : ℝ) (hU : Real.sqrt (∫ x, Gp x ∂μ) ≤ U)
    (hV₀ : Real.sqrt (∫ x, Gv x ∂μ) ≤ V₀) :
    Real.sqrt (∫ y in closedBall c r, a y ^ (2*M) * ‖V y‖^2) ≤ V₀ ∧
    Real.sqrt (∫ y in closedBall c r, a y ^ (2*M) * ‖P y - V y‖^2) ≤ U + V₀ := by
  have hm := (n6InverseChartMeasure μ A D z τ hA hD hz hτ hchart hinv c r hball).1
  have hp := (Q484.PackSeven.n6BallEnergyRestrictionMap μ Gp ip np c r M a P τ hτ hm bp).trans hU
  have hv := (Q484.PackSeven.n6BallEnergyRestrictionMap μ Gv iv nv c r M a V τ hτ hm bv).trans hV₀
  exact ⟨hv, (n6WeightedBallTriangle c r a P V M ha hP hV).2 U V₀ hp hv⟩

#print axioms n6ChartPairEnergy
end Q484.Arch
