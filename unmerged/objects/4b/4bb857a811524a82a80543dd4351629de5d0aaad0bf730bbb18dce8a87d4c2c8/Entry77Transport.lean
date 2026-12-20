import Q484.Katz.Entry77JetSolution
import Q484.Katz.Entry77JetShort
import Q484.CrystalFull.JetShiftStandardODE

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

attribute [local instance] powerSeriesCharZero

theorem Entry77Pure.transportSolution (h : Entry77Pure L prime B) (t₀ t e : L)
    (u : K) (eq : algebraMap L K t₀ + u = algebraMap L K t) (hu : ‖u‖ < 1)
    {σ : Type} [Fintype σ] (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a v : σ → K) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (traceTransportValue a) * W.map (traceTransportValue a) = 1)
    (last : P.map (traceTransportValue (a+u•v)) * W.map (traceTransportValue (a+u•v)) = 1)
    (d : PowerSeries K) (hd : d ∈ jetConvergent u) (α β k : PowerSeries K)
    (flow : (jetShiftMatrix P a v).map PowerSeries.derivative =
      jetShiftLongConnection d α β k * jetShiftMatrix P a v)
    (gauge : let x := PowerSeries.C (algebraMap L K t₀) + PowerSeries.X
      (2*x*(x-1)) • !![α,β;-k,-α] =
          entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K))
    (comparison :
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
  obtain ⟨Y,system,init,endpoint⟩ := entry77JetShort P W a v hq hs hs' ha hv hP inv
    u hu _ hd _ _ _ flow (algebraMap L K t₀) gauge
  apply h.jetSolution t₀ t e u eq Y system init
  have jj : entry77Sign K * entry77Sign K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entry77Sign,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  change B = traceGauge (-PowerSeries.constantCoeff d) * P.map (traceTransportValue a) *
    (W.map (traceTransportValue (a+u•v)) * traceGauge (jetAt u ⟨d,hd⟩)) at comparison
  have mid := mul_eq_one_comm.mp inv
  rw [endpoint,comparison]
  change entry77Sign K * (traceGauge (-jetAt u ⟨d,hd⟩) * P.map (traceTransportValue (a+u•v)) *
    (W.map (traceTransportValue a) * traceGauge (PowerSeries.constantCoeff d))) * entry77Sign K * _ = 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (entry77Sign K) (entry77Sign K),jj,one_mul,
    ← Matrix.mul_assoc (traceGauge (PowerSeries.constantCoeff d)),trace_gauge_mul_neg,one_mul,
    ← Matrix.mul_assoc (W.map (traceTransportValue a)),mid,one_mul,
    ← Matrix.mul_assoc (P.map (traceTransportValue (a+u•v))),last,one_mul,
    ← Matrix.mul_assoc (traceGauge (-jetAt u ⟨d,hd⟩)),trace_gauge_neg_mul,one_mul,jj]

#print axioms Entry77Pure.transportSolution
end Q484.Katz
