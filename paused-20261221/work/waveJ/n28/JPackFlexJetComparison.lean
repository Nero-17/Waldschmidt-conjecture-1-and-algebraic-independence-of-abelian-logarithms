import Q484.Katz.Entry77Transport
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
attribute [local instance] powerSeriesCharZero

set_option maxHeartbeats 1400000 in
theorem flexJetComparison (c u : K) (hu : ‖u‖ < 1)
    {σ : Type} [Fintype σ] (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a v : σ → K) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (traceTransportValue a) * W.map (traceTransportValue a) = 1)
    (last : P.map (traceTransportValue (a+u•v)) * W.map (traceTransportValue (a+u•v)) = 1)
    (d : PowerSeries K) (hd : d ∈ jetConvergent u) (α β k : PowerSeries K)
    (flow : (jetShiftMatrix P a v).map PowerSeries.derivative =
      jetShiftLongConnection d α β k * jetShiftMatrix P a v)
    (gauge : let x := PowerSeries.C c + PowerSeries.X
      (2*x*(x-1)) • !![α,β;-k,-α] =
          entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K)) :
    let B := traceGauge (-PowerSeries.constantCoeff d) * P.map (traceTransportValue a) *
        (W.map (traceTransportValue (a+u•v)) * traceGauge (jetAt u ⟨d,hd⟩))
    ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77JetD u c) = entry77GaugeA (entry77X u c) * Y ∧
      Y.map (entry77Center u) = 1 ∧
      Y.map (entry77Endpoint u) * (entry77Sign K * B * entry77Sign K) = 1 ∧
      IsUnit B.det := by
  intro B
  obtain ⟨Y,system,init,endpoint⟩ := entry77JetShort P W a v hq hs hs' ha hv hP inv
    u hu d hd α β k flow c gauge
  have he : Y.map (entry77Endpoint u) * (entry77Sign K * B * entry77Sign K) = 1 := by
    unfold B
    have jj : entry77Sign K * entry77Sign K = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [entry77Sign,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
    have mid := mul_eq_one_comm.mp inv
    rw [endpoint]
    change entry77Sign K * (traceGauge (-jetAt u ⟨d,hd⟩) * P.map (traceTransportValue (a+u•v)) *
      (W.map (traceTransportValue a) * traceGauge (PowerSeries.constantCoeff d))) * entry77Sign K * _ = 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (entry77Sign K) (entry77Sign K),jj,one_mul,
      ← Matrix.mul_assoc (traceGauge (PowerSeries.constantCoeff d)),trace_gauge_mul_neg,one_mul,
      ← Matrix.mul_assoc (W.map (traceTransportValue a)),mid,one_mul,
      ← Matrix.mul_assoc (P.map (traceTransportValue (a+u•v))),last,one_mul,
      ← Matrix.mul_assoc (traceGauge (-jetAt u ⟨d,hd⟩)),trace_gauge_neg_mul,one_mul,jj]
  refine ⟨Y,system,init,he,?_⟩
  have he' := congrArg Matrix.det he
  simp only [Matrix.det_mul,Matrix.det_one] at he'
  have hn : B.det ≠ 0 := by
    intro hz
    simp [hz] at he'
  exact isUnit_iff_ne_zero.mpr hn

end Q484.Katz
