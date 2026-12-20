import Q484.HeightDisk.ZetaTangent
import Q484.HeightDisk.PointTangent
import Q484.HeightDisk.ZetaChord
import Q484.HeightDisk.LongLContinuous
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries Q484.HeightGrid Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem zetaDouble (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    let x := longPointX E W T q
    let y := longPointY E W T q
    longL E W T (q+q) = longL E W T q + longL E W T q +
      (E.toAffine.slope x x y y + E.a₁/2) := by
  have hn : q+q ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hne
  have hd : ‖q+q‖ ≤ ((p:ℝ)^6)⁻¹ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq hq)
  have hl := longLContinuous p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  have hl₂ := longLContinuous p E W T h1 h2 h3 h4 h6 hw hflow (q+q) hd hn
  obtain ⟨hx,hy,hD,hs⟩ := pointTangent p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  refine Eq.trans (zetaTangent _ _ _ q _ _ hl hl₂ hx hy hD ?_) (congrArg (fun t => longL E W T q + longL E W T q + t) hs)
  have hneg : q ≠ -q := fun e => hn (eq_neg_iff_add_eq_zero.mp e)
  have hb : ∀ᶠ r in 𝓝 q, ‖r‖ ≤ ((p:ℝ)^6)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds q (norm_pos_iff.mpr hne)] with r hr
    have hr' : ‖r - q‖ < ‖q‖ := by simpa only [Metric.mem_ball,dist_eq_norm] using hr
    calc
      ‖r‖ = ‖r - q + q‖ := by rw [sub_add_cancel]
      _ ≤ max ‖r - q‖ ‖q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le (hr'.le.trans hq) hq
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds hneg).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hrn hrneg hrq
  have hsqr : q^2 ≠ r^2 := by
    intro e
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e.symm).elim (show r ≠ q from hrq) hrneg
  exact zetaChord p E W T h1 h2 h3 h4 h6 hw hflow q r hq hr hne hrn hsqr

#print axioms zetaDouble
end Q484.HeightDisk
