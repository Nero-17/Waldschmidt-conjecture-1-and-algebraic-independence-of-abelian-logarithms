import Q484.CrystalFull.JetShiftGaugeShort
import Q484.CrystalFull.JetShiftMatrix
import Q484.CrystalFull.JetShiftValue
import Q484.CrystalFull.JetMovingEndpoint

namespace Q484.CrystalFull
open PowerSeries Q484.Crystal
variable {σ R K : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype σ]

theorem jetShiftGauge_endpoint (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    {q r : ℝ} (hL : ∀ i j n, ‖coeff n (L i j)‖ ≤ q*((n:ℝ)+1))
    (u : K) (hu : ‖u‖ ≤ r) (hr : r < 1) (conv : ∀ i j, L i j ∈ jetConvergent u)
    (i j : Fin 2) : ‖jetEndpointMatrix u L conv i j‖ ≤ q/(1-r)^2 := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hL i j 0)
  apply (jetShiftSum ((norm_nonneg _).trans hu) hr hq (fun n => coeff n (L i j)*u^n) ?_).2
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_mul (hL i j n) (pow_le_pow_left₀ (norm_nonneg _) hu n)
    (by positivity) (by positivity)

theorem jetShiftGauge_start (B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r)
    (hB : ∀ i j d, ‖MvPowerSeries.coeff d (B i j)‖ ≤ max 1 (q * d.degree))
    (i j : Fin 2) : ‖B.map (traceTransportValue a) i j‖ ≤ q/(1-r)^2 := by
  have hn := zero_le_one.trans hq
  have h (d : σ →₀ ℕ) : ‖MvPowerSeries.coeff d (B i j)‖ ≤ q*((d.degree:ℝ)+1) := by
    rw [mul_add,mul_one]
    exact (hB i j d).trans (max_le (hq.trans (le_add_of_nonneg_left (by positivity)))
      (le_add_of_nonneg_right hn))
  change ‖traceTransportValue a (B i j)‖ ≤ _
  rw [← jetShiftSeries_constantCoeff (B i j) a 0 hr hr' ha h,← coeff_zero_eq_constantCoeff]
  simpa using (jetShiftSeries_bound (B i j) a 0 hr hr' ha (fun _ => by simp) h 0).2

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem jetShiftGauge_initial (s : PowerSeries K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (B : Matrix (Fin 2) (Fin 2) K)
    (h : L.map constantCoeff * B = 1) :
    (traceGauge (-s) * L * (B * traceGauge (constantCoeff s)).map PowerSeries.C).map
      constantCoeff = 1 := by
  have mapmul (M N : Matrix (Fin 2) (Fin 2) (PowerSeries K)) :
      (M*N).map constantCoeff = M.map constantCoeff * N.map constantCoeff := by
    ext i j
    simp [Matrix.mul_apply]
  have hc (M : Matrix (Fin 2) (Fin 2) K) :
      (M.map PowerSeries.C).map constantCoeff = M := by
    ext i j
    simp
  have hs : (traceGauge (-s)).map constantCoeff = traceGauge (-constantCoeff s) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceGauge]
  rw [mapmul,mapmul,hc,hs,← mul_assoc, mul_assoc (traceGauge _) _ B,h,mul_one,
    trace_gauge_neg_mul]

end Q484.CrystalFull
