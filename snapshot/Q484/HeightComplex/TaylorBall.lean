import Q484.HeightComplex.TaylorRows
import Q484.FourierCut.PolyBall

namespace Q484.Height
open MvPolynomial Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main
open Q484.FourierCut Q484.Arch Q484.Smooth Q484.QuantTheta
open scoped Classical Matrix

variable {σ F : Type} [Field F] {M d J m N : ℕ} {ρ B r H u δ W R : ℝ}
    {A : Type} [Fintype A] [DecidableEq A] [NeZero N]

/-- Start with the analytic generators, an unweighted approximation to the
elliptic and toric factors, and the rounded polynomial over the ground field. -/
theorem taylorPolynomialRow (e : Fin d ≃ Letter A) (D : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : FullGrid A N)
    (P Q : MvPolynomial σ ℂ) (v : (Fin d → ℂ) → σ → ℂ)
    (τ : F →+* ℂ) (q : MvPolynomial σ F) (L : (Fin d → ℂ) → ℂ)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖symbolDirections D i‖ ≤ ρ*B)
    (hW : 1 ≤ W) (hR : 8 * R ≤ (M : ℝ))
    (hδ : (r + H * ((1 / 2 : ℝ)^M * 2) + u * Real.exp R) * B^J ≤ δ) :
    let x := fun i => (gridPoint (fullGridEquiv A N y ∘ e) i : ℂ)
    let f := fun z => eval (v z) (MvPolynomial.map τ q)
    (∀ i, AnalyticOnNhd ℂ (fun z => v z i) (Metric.closedBall x ρ)) →
    (∀ z ∈ Metric.closedBall x ρ, ∀ i, ‖v z i‖ ≤ W) →
    (∀ z ∈ Metric.closedBall x ρ, ‖eval (v z) P‖ ≤ R) →
    (∀ z ∈ Metric.closedBall x ρ, ‖eval (v z) Q‖ ≤ H) →
    (∀ z ∈ Metric.closedBall x ρ, ‖f z - eval (v z) (Q * taylorExpPoly P M)‖ ≤ r) →
    (∀ z ∈ Metric.closedBall x ρ, ‖eval (v z) Q - L z‖ ≤ u) →
    (∀ z ∈ Metric.closedBall x ρ,
      Complex.exp (sourceModeLinear w z) = L z * Complex.exp (eval (v z) P)) →
    ∀ k : Fin d → ℕ, (∑ i, k i) < J →
      ‖holoMultiDeriv (symbolDirections D) k f x / (∏ i, ((k i).factorial : ℂ)) -
        mixedMode e D w y k‖ ≤ δ := by
  intro x f ha hz hp hq hr hu he
  refine taylorFrequencyRow e D w y P Q v f
    (fun k => holoMultiDeriv (symbolDirections D) k f x / (∏ i, ((k i).factorial : ℂ)))
    hρ hB hv hδ (polyBall τ q v le_rfl hW ha hz).1
    (fun z h => (mul_le_mul_of_nonneg_left (hp z h) (by norm_num : (0:ℝ) ≤ 8)).trans hR)
    hq hr ?_ (fun _ _ => rfl)
  intro z h
  rw [he z h, ← sub_mul, norm_mul]
  refine mul_le_mul (hu z h) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hu z h))
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (hp z h)

end Q484.Height
