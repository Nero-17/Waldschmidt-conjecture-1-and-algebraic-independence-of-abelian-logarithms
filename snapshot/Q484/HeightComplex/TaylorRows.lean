import Q484.HeightComplex.Taylor

namespace Q484.Height
open MvPolynomial Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main
open Q484.FourierCut Q484.Arch Q484.Smooth Q484.QuantTheta
open scoped Classical Matrix
noncomputable section

variable {σ : Type} {M d J m N : ℕ} {ρ B r H u δ : ℝ}
    {A : Type} [Fintype A] [DecidableEq A] [NeZero N]

theorem taylorFrequencyRow (e : Fin d ≃ Letter A) (D : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : FullGrid A N)
    (P Q : MvPolynomial σ ℂ) (v : (Fin d → ℂ) → σ → ℂ)
    (f : (Fin d → ℂ) → ℂ) (rows : (Fin d → ℕ) → ℂ)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖symbolDirections D i‖ ≤ ρ*B)
    (hδ : (r + H * ((1 / 2 : ℝ)^M * 2) + u) * B^J ≤ δ) :
    let x := fun i => (gridPoint (fullGridEquiv A N y ∘ e) i : ℂ)
    (∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ f z) →
    (∀ z ∈ Metric.closedBall x ρ, 8 * ‖eval (v z) P‖ ≤ (M : ℝ)) →
    (∀ z ∈ Metric.closedBall x ρ, ‖eval (v z) Q‖ ≤ H) →
    (∀ z ∈ Metric.closedBall x ρ, ‖f z - eval (v z) (Q * taylorExpPoly P M)‖ ≤ r) →
    (∀ z ∈ Metric.closedBall x ρ,
      ‖eval (v z) Q * Complex.exp (eval (v z) P) - Complex.exp (sourceModeLinear w z)‖ ≤ u) →
    (∀ k : Fin d → ℕ, (∑ i, k i) < J →
      rows k = holoMultiDeriv (symbolDirections D) k f x / (∏ i, ((k i).factorial : ℂ))) →
    ∀ k : Fin d → ℕ, (∑ i, k i) < J → ‖rows k - mixedMode e D w y k‖ ≤ δ := by
  intro x ha hp hq hr hu hj
  exact sourceApproxRow e D w y f rows hρ hB hv hδ ha
    (fun z hz => taylorChart_error P Q (v z) _ _ (hp z hz) (hq z hz) (hr z hz) (hu z hz)) hj

end
end Q484.Height
