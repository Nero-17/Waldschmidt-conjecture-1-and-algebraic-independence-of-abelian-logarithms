import Q484.CrystalFull.JetShiftShortEndpoint
import Q484.CrystalFull.JetShiftGaugeFlow
import Q484.Crystal.TraceTransportPathODE

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries Matrix
variable {σ τ K : Type*} [NormedField K] [Fintype σ] [Fintype τ]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
set_option maxHeartbeats 1600000

theorem jetShiftShort_side (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a v : σ → K) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (traceTransportValue a) * W.map (traceTransportValue a) = 1)
    (u : K) (hu : ‖u‖ < 1) (c : PowerSeries K) (hc : c ∈ jetConvergent u)
    (α β k : PowerSeries K)
    (hflow : (jetShiftMatrix P a v).map derivative =
      jetShiftLongConnection c α β k * jetShiftMatrix P a v) :
    let L := jetShiftShort P W a v c
    ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
      jetEndpointMatrix u L conv =
        traceGauge (-jetAt u ⟨c,hc⟩) * P.map (traceTransportValue (a+u•v)) *
          (W.map (traceTransportValue a) * traceGauge (constantCoeff c)) ∧
      L.map constantCoeff = 1 ∧ L.map derivative = !![α,β;-k,-α] * L := by
  intro L
  have mid (i j : Fin 2) : jetShiftMatrix P a v i j ∈ jetConvergent u :=
    jetShiftConvergent u hu _ (fun n => (jetShiftMatrix_bound P a v hq hs hs' ha hv hP i j n).2)
  have conv : ∀ i j, L i j ∈ jetConvergent u :=
    jetEndpointMatrix_mul_mem u _ _
      (jetEndpointMatrix_mul_mem u _ _ (jetEndpointMatrix_gauge_mem u c hc) mid)
      (jetEndpointMatrix_C_mem u (W.map (traceTransportValue a) * traceGauge (constantCoeff c)))
  exact ⟨conv,jetShiftShort_endpoint P W a v hq hs hs' ha hv hP u hu c hc conv,
    jetShiftShort_init P W a v c hq hs hs' ha hP inv,
    jetShiftShort_flow P W a v c α β k hflow⟩

theorem jetShiftShort_compare (u : K) (hu : ‖u‖ < 1) (α β k : PowerSeries K)
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a v : σ → K) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (traceTransportValue a) * W.map (traceTransportValue a) = 1)
    (c : PowerSeries K) (hc : c ∈ jetConvergent u)
    (hflow : (jetShiftMatrix P a v).map derivative =
      jetShiftLongConnection c α β k * jetShiftMatrix P a v)
    (P' W' : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K))
    (b w : τ → K) {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (ht' : t < 1)
    (hb : ∀ i, ‖b i‖ ≤ t) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hP' : ∀ i j d, ‖MvPowerSeries.coeff d (P' i j)‖ ≤ max 1 (r*d.degree))
    (inv' : P'.map (traceTransportValue b) * W'.map (traceTransportValue b) = 1)
    (c' : PowerSeries K) (hc' : c' ∈ jetConvergent u)
    (hflow' : (jetShiftMatrix P' b w).map derivative =
      jetShiftLongConnection c' α β k * jetShiftMatrix P' b w) :
    traceGauge (-jetAt u ⟨c,hc⟩) * P.map (traceTransportValue (a+u•v)) *
      (W.map (traceTransportValue a) * traceGauge (constantCoeff c)) =
    traceGauge (-jetAt u ⟨c',hc'⟩) * P'.map (traceTransportValue (b+u•w)) *
      (W'.map (traceTransportValue b) * traceGauge (constantCoeff c')) := by
  obtain ⟨m,em,zm,dm⟩ := jetShiftShort_side P W a v hq hs hs' ha hv hP inv u hu c hc α β k hflow
  obtain ⟨n,en,zn,dn⟩ := jetShiftShort_side P' W' b w hr ht ht' hb hw hP' inv' u hu c' hc' α β k hflow'
  have eq := trace_transport_path_unique _ _ _ dm zm dn zn
  rw [← em,← en]
  exact (show ∀ (X Y : Matrix (Fin 2) (Fin 2) (PowerSeries K)), X = Y →
    ∀ hx hy, jetEndpointMatrix u X hx = jetEndpointMatrix u Y hy from
    by rintro X _ rfl _ _; rfl) _ _ eq m n
#print axioms jetShiftShort_side
#print axioms jetShiftShort_compare
end Q484.CrystalFull
