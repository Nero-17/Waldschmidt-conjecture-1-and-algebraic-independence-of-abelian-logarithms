import Q484.CrystalFull.JetShiftMatrix
import Q484.CrystalFull.JetShiftValue
import Q484.Crystal.TraceTransportGauge

namespace Q484.CrystalFull
open Q484.Crystal
variable {σ K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype σ]

theorem jetShiftMatrix_zero (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q * d.degree)) :
    (jetShiftMatrix P a b).map PowerSeries.constantCoeff = P.map (traceTransportValue a) := by
  ext i j
  apply jetShiftSeries_constantCoeff (P i j) a b (q:=q) hr hr' ha
  intro d
  have hn := mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg (α:=ℝ) d.degree)
  exact (hP i j d).trans (max_le (by linarith) (by linarith))

noncomputable def jetShiftShort (P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) (c : PowerSeries K) :=
  traceGauge (-c) * jetShiftMatrix P a b *
    (R.map (traceTransportValue a) * traceGauge (PowerSeries.constantCoeff c)).map PowerSeries.C

theorem jetShiftShort_init (P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) (c : PowerSeries K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q * d.degree))
    (hR : P.map (traceTransportValue a) * R.map (traceTransportValue a) = 1) :
    (jetShiftShort P R a b c).map PowerSeries.constantCoeff = 1 := by
  have hg : (traceGauge (-c)).map PowerSeries.constantCoeff =
      traceGauge (-PowerSeries.constantCoeff c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceGauge]
  have hh (M : Matrix (Fin 2) (Fin 2) K) :
      (M.map PowerSeries.C).map PowerSeries.constantCoeff = M := by
    ext i j
    simp
  rw [jetShiftShort,Matrix.map_mul,Matrix.map_mul,hg,hh,
    jetShiftMatrix_zero P a b hq hr hr' ha hP,Matrix.mul_assoc,
    ← Matrix.mul_assoc (P.map (traceTransportValue a)),hR,Matrix.one_mul,trace_gauge_neg_mul]

end Q484.CrystalFull
