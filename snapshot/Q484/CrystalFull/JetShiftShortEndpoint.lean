import Q484.CrystalFull.JetShiftEndpoint
import Q484.CrystalFull.JetShiftEvalProduct
import Q484.CrystalFull.JetShiftInit

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries Matrix
variable {σ K : Type*} [NormedField K] [Fintype σ] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

theorem jetShiftShort_endpoint (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (u : K) (hu : ‖u‖ < 1) (c : PowerSeries K) (hc : c ∈ jetConvergent u)
    (conv : ∀ i j, jetShiftShort P W a b c i j ∈ jetConvergent u) :
    jetEndpointMatrix u (jetShiftShort P W a b c) conv =
      traceGauge (-jetAt u ⟨c,hc⟩) * P.map (traceTransportValue (a+u•b)) *
      (W.map (traceTransportValue a) * traceGauge (constantCoeff c)) := by
  have mid (i j : Fin 2) : jetShiftMatrix P a b i j ∈ jetConvergent u :=
    jetShiftConvergent u hu _ (fun n => (jetShiftMatrix_bound P a b hq hr hr' ha hb hP i j n).2)
  have e := jetEndpointMatrix_gauge_mul_C u c hc (jetShiftMatrix P a b) mid
    (W.map (traceTransportValue a) * traceGauge (constantCoeff c)) conv
  rw [jetShiftMatrix_endpoint P a b hq hr hr' ha hb hP u hu mid] at e
  exact e

theorem jetShiftShort_inverse (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (u : K) (hu : ‖u‖ < 1) (c : PowerSeries K) (hc : c ∈ jetConvergent u)
    (conv : ∀ i j, jetShiftShort P W a b c i j ∈ jetConvergent u)
    (start : W.map (traceTransportValue a) * P.map (traceTransportValue a) = 1)
    (last : P.map (traceTransportValue (a+u•b)) * W.map (traceTransportValue (a+u•b)) = 1) :
    (jetEndpointMatrix u (jetShiftShort P W a b c) conv)⁻¹ =
      traceGauge (-constantCoeff c) * P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+u•b)) * traceGauge (jetAt u ⟨c,hc⟩)) := by
  rw [jetShiftShort_endpoint P W a b hq hr hr' ha hb hP u hu c hc conv]
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (traceGauge (constantCoeff c)),trace_gauge_mul_neg,one_mul,
    ← Matrix.mul_assoc (W.map (traceTransportValue a)),start,one_mul,
    ← Matrix.mul_assoc (P.map (traceTransportValue (a+u•b))),last,one_mul,trace_gauge_neg_mul]

end Q484.CrystalFull
