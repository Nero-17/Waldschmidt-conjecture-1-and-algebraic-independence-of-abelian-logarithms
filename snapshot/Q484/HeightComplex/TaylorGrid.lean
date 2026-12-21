import Q484.HeightComplex.TaylorEmbedded
import Q484.QuantFull.SourceApproxRow

namespace Q484.Height
open MvPolynomial Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main
open Q484.FourierCut Q484.Arch Q484.Smooth Q484.QuantTheta Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 1800000

theorem taylorGridJet {K σ U : Type} [Field K] [Fintype σ] {d J m N : ℕ}
    {ρ B ε δ : ℝ} {A : Type} [Fintype A] [DecidableEq A] [NeZero N]
    (e : Fin d ≃ Letter A) (D : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : FullGrid A N)
    (τ : K →+* ℂ) (W : Fin d → σ → MvPolynomial σ K)
    (q : U → MvPolynomial σ K) (b : (Fin d → ℂ) → σ → ℂ) (u : U)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖symbolDirections D i‖ ≤ ρ*B)
    (hδ : ε * B^J ≤ δ) :
    let x := fun i => (gridPoint (fullGridEquiv A N y ∘ e) i : ℂ)
    let v := symbolDirections D
    (∀ j, AnalyticOnNhd ℂ (fun z => b z j) (Metric.closedBall x ρ)) →
    (∀ (z : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (x + ∑ i, (a • z) i • v i) j)
        (∑ i, z i * eval (b (x + ∑ l, (t • z) l • v l)) (MvPolynomial.map τ (W i j))) t) →
    (∀ z ∈ Metric.closedBall x ρ, ‖eval (b z) (MvPolynomial.map τ (q u)) -
      Complex.exp (sourceModeLinear w z)‖ ≤ ε) →
    ∀ k : Fin d → ℕ, (∑ i, k i) < J →
      ‖eval (b x) (MvPolynomial.map τ (mixedJetPoly W q u k)) - mixedMode e D w y k‖ ≤ δ := by
  intro x v ha hd he
  have hf (z) (hz : z ∈ Metric.closedBall x ρ) (s : MvPolynomial σ ℂ) :
      AnalyticAt ℂ (fun t => eval (b t) s) z := by
    induction s using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact analyticAt_const
    | add a c ia ic => simp only [map_add]; exact ia.add ic
    | mul_X a j ia => simp only [map_mul, eval_X]; exact ia.mul (ha j z hz)
  exact sourceApproxRow e D w y (fun z => eval (b z) (MvPolynomial.map τ (q u)))
    (fun k => eval (b x) (MvPolynomial.map τ (mixedJetPoly W q u k))) hρ hB hv hδ
    (fun z hz => hf z hz _) he (fun k _ => (taylorEmbeddedJet τ W q b v x
      (fun j => ha j x (Metric.mem_closedBall_self hρ.le)) hd u k).symm)

#print axioms taylorGridJet
end Q484.Height
