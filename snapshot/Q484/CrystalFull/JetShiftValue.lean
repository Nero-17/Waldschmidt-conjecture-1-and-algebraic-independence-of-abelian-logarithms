import Q484.CrystalFull.JetShiftSeries
import Q484.Crystal.TraceTransportEvaluate

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries Filter Topology
variable {σ K : Type*} [NormedField K] [Fintype σ]

theorem jetShiftLayer_zero (P : MvPowerSeries σ K) (a b : σ → K) (D : ℕ) :
    jetShiftLayer P a b D 0 = ∑ d ∈ jetShiftDegrees σ D, traceTransportTerm a P d := by
  unfold jetShiftLayer
  apply Finset.sum_congr rfl
  intro d _
  simp [traceTransportTerm,coeff_zero_eq_constantCoeff,jetShiftMon,Finsupp.prod]

theorem jetShiftSeries_value [CompleteSpace K] (P : MvPowerSeries σ K) (a b : σ → K)
    (hs : Summable (traceTransportTerm a P)) :
    constantCoeff (jetShiftSeries P a b) = traceTransportValue a P := by
  classical
  rw [← coeff_zero_eq_constantCoeff,jetShiftSeries,coeff_mk,traceTransportValue]
  refine HasSum.tsum_eq ((hs.hasSum.tsum_fiberwise (fun d => d.degree)).congr_fun ?_)
  intro D
  rw [Nat.zero_add,jetShiftLayer_zero]
  have he : (fun d : σ →₀ ℕ => d.degree) ⁻¹' {D} = (jetShiftDegrees σ D : Set (σ →₀ ℕ)) := by
    ext d
    simp
  rw [he,tsum_fintype]
  exact (Finset.sum_attach (jetShiftDegrees σ D) (traceTransportTerm a P)).symm

variable [IsUltrametricDist K] [CompleteSpace K]

theorem jetShiftSeries_constantCoeff (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1)) :
    constantCoeff (jetShiftSeries P a b) = traceTransportValue a P := by
  apply jetShiftSeries_value
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hP 0)
  have hlim : Tendsto (fun n : ℕ => q*((n:ℝ)+1)*r^n) atTop (𝓝 0) := by
    simpa only [mul_assoc,add_mul,one_mul,zero_add,mul_zero] using
      ((tendsto_self_mul_const_pow_of_lt_one hr hr').add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')).const_mul q
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (hlim.comp (trace_transport_degree (σ := σ)))
  intro d
  unfold traceTransportTerm
  rw [norm_mul]
  exact mul_le_mul (hP d) (trace_transport_monomial_norm a r ha d) (norm_nonneg _) (by positivity)

end Q484.CrystalFull
