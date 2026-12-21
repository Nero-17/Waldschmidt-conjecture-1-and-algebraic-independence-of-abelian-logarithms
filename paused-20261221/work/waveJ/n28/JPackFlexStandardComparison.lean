import JPackFlexJetComparison
import Q484.Katz.Entry77Legendre

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPolynomial
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K]
attribute [local instance] powerSeriesCharZero
set_option maxHeartbeats 1800000 in
theorem flexStandardComparison (t₀ : L) (h0 : t₀ ≠ 0) (h1 : t₀ ≠ 1)
    (u : K) (hu : ‖u‖ < 1)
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
    (hd : MvPolynomial.aeval (jetShiftLine a v) c ∈ jetConvergent u) :
    let d := MvPolynomial.aeval (jetShiftLine a v) c
    let B := traceGauge (-PowerSeries.constantCoeff d) * P.map (traceTransportValue a) *
        (W.map (traceTransportValue (a+u•v)) * traceGauge (jetAt u ⟨d,hd⟩))
    ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77JetD u (algebraMap L K t₀)) =
        entry77GaugeA (entry77X u (algebraMap L K t₀)) * Y ∧
      Y.map (entry77Center u) = 1 ∧
      Y.map (entry77Endpoint u) * (entry77Sign K * B * entry77Sign K) = 1 ∧
      IsUnit B.det := by
  let φ := algebraMap L K
  have disc := entry77LegDisc t₀ h0 h1
  have flow := jetShiftStandard_ode (σ:=Empty) φ (entry77LegA t₀) (entry77LegB t₀) disc
    P a v hq hs hs' ha hv hP c U V sys hU hV
  exact flexJetComparison (φ t₀) u hu P W a v hq hs hs' ha hv hP inv last
    _ hd _ _ _ flow (entry77Invariants (σ:=Empty) φ t₀ disc)

end Q484.Katz
