import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.AffineChart

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem paramVelocity (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0)
    (hx : HasDerivAt (longPointX E W T)
      (2 * longPointY E W T q + E.a₁ * longPointX E W T q + E.a₃) q)
    (hy : HasDerivAt (longPointY E W T)
      (3*(longPointX E W T q)^2+2*E.a₂*longPointX E W T q+E.a₄-E.a₁*longPointY E W T q) q) :
    let t := q*hValue T q
    let w := -1 / longPointY E W T q
    HasDerivAt (fun z => z*hValue T z)
      (1 - E.a₁*t - E.a₂*t^2 - 2*E.a₃*w - 2*E.a₄*t*w - 3*E.a₆*w^2) q := by
  dsimp only
  obtain ⟨he,_,_,hn,ht,_⟩ := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  have hv := (affineChartVelocity E _ _ hn he).2
  rw [ht, ← hv]
  have hd := hx.neg.div hy hn
  have hloc : (fun z => z*hValue T z) =ᶠ[𝓝 q] (fun z => -longPointX E W T z / longPointY E W T z) := by
    filter_upwards [Metric.ball_mem_nhds q (norm_pos_iff.mpr hne), eventually_ne_nhds hne] with z hz hnz
    rw [Metric.mem_ball,dist_eq_norm] at hz
    have hz' : ‖z‖ ≤ ((p:ℝ)^6)⁻¹ := by
      calc
        _ = ‖(z-q)+q‖ := by rw [sub_add_cancel]
        _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz.le.trans hq) hq)
    exact (longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hz' hnz).2.2.2.2.1
  apply HasDerivAt.congr_of_eventuallyEq _ hloc
  convert hd using 1 <;> simp only [Pi.neg_apply, Pi.div_apply] <;> ring

#print axioms paramVelocity
end Q484.HeightDisk

