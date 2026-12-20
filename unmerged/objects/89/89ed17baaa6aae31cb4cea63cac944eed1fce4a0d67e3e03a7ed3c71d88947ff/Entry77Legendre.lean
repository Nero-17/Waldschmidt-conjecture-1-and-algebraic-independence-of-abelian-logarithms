import Q484.Katz.Entry77Transport
import Q484.Katz.Entry77InvariantMatrix
import Q484.CrystalFull.JetShiftStandardODE

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.legendre (h : Entry77Pure L prime B) (t₀ t e : L)
    (h0 : t₀ ≠ 0) (h1 : t₀ ≠ 1)
    (u : K) (eq : algebraMap L K t₀ + u = algebraMap L K t) (hu : ‖u‖ < 1)
    {σ : Type} [Fintype σ] (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a v : σ → K) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (traceTransportValue a) * W.map (traceTransportValue a) = 1)
    (last : P.map (traceTransportValue (a+u•v)) * W.map (traceTransportValue (a+u•v)) = 1)
    (c U V : MvPolynomial σ K)
    (sys : ∀ k, MvPolynomial.aeval (MvPowerSeries.X : σ → MvPowerSeries σ K) (U^3-27*V^2) •
      P.map (MvPowerSeries.pderiv k) =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (MvPowerSeries.X : σ → MvPowerSeries σ K)) * P)
    (hU : MvPolynomial.aeval (jetShiftLine a v) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegA t₀).map (algebraMap L K)))
    (hV : MvPolynomial.aeval (jetShiftLine a v) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegB t₀).map (algebraMap L K)))
    (hd : MvPolynomial.aeval (jetShiftLine a v) c ∈ jetConvergent u)
    (comparison : let d := MvPolynomial.aeval (jetShiftLine a v) c
      B = traceGauge (-PowerSeries.constantCoeff d) * P.map (traceTransportValue a) *
        (W.map (traceTransportValue (a+u•v)) * traceGauge (jetAt u ⟨d,hd⟩))) :
    let D := entry77JetD u (algebraMap L K t₀)
    let x := entry77X u (algebraMap L K t₀)
    ∀ f g : entry77Ring u, D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center u f = 1 → entry77Center u g = 0 →
    entry77Center u (D f) = algebraMap L K e → entry77Center u (D g) = 1 →
    entry77Endpoint u f * entry77Endpoint u (D g) - entry77Endpoint u g * entry77Endpoint u (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint u f,entry77Endpoint u g;
        entry77Endpoint u (D f),entry77Endpoint u (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  let φ := algebraMap L K
  have disc := entry77LegDisc t₀ h0 h1
  have flow := jetShiftStandard_ode (σ:=Empty) φ (entry77LegA t₀) (entry77LegB t₀) disc
    P a v hq hs hs' ha hv hP c U V sys hU hV
  exact h.transportSolution t₀ t e u eq hu P W a v hq hs hs' ha hv hP inv last
    _ hd _ _ _ flow (entry77Invariants (σ:=Empty) φ t₀ disc) comparison

#print axioms Entry77Pure.legendre
end Q484.Katz
