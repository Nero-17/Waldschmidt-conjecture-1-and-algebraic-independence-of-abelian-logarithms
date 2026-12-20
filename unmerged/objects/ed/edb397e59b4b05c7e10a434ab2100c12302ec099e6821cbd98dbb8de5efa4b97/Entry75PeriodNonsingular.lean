import Q484.HeightFull.HJetComplex
import Q484.Crystal.TracePeriodPrimitive
import Q484.JointCrystal.Entry75GermY
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Crystal Q484.HeightFull WeierstrassCurve.Affine Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 2000000
theorem entry75PeriodRegular (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (hy : ℘'[L] z = 0) (hx : 6*(℘[L] z * ℘[L] z) - L.g₂/2 = 0) : False := by
  have avoid : ∀ᶠ w in 𝓝 z, w ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have jet := HJet.complex_local (g := L.g₂) (X := ℘[L]) (Y := ℘'[L])
    (ζ := tracePeriodZeta L) (tracePeriodZeta L z)
    (avoid.mono (trace_period_dx L))
    (avoid.mono fun w hw => by simpa only [sq] using trace_period_dy L w hw)
    (avoid.mono (trace_period_zeta_deriv L))
  have cj := HJet.complex_local (z := z) (g := L.g₂) (X := fun _ => ℘[L] z)
    (Y := fun _ => 0) (ζ := fun w => -℘[L] z * w) (-℘[L] z * z)
    (Eventually.of_forall fun w => hasDerivAt_const w _)
    (Eventually.of_forall fun w => by rw [hx]; exact hasDerivAt_const w _)
    (Eventually.of_forall fun w => by simpa using (hasDerivAt_id' w).const_mul (-℘[L] z))
  have eq (n : ℕ) : iteratedDeriv n ℘'[L] z = iteratedDeriv n (fun _ : ℂ => (0:ℂ)) z :=
    (jet.uniq cj (by simp) (by simp [hy]) (by simp) n).2.1
  obtain ⟨r,hr,hrd⟩ := Metric.eventually_nhds_iff_ball.mp
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_analyticAt
  have hb : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z r :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)
  obtain ⟨w,hw,hn⟩ := (hb.and (entry75GermY L z hz)).exists
  have hs := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ ℘'[L] (Metric.ball z r) from
      fun u hu => (hrd u hu).differentiableAt.differentiableWithinAt) hw
  have hc := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ (fun _ : ℂ => (0:ℂ)) (Metric.ball z r) from
      differentiableOn_const _) hw
  simp only [eq] at hs
  exact hn (hs.unique hc)

theorem entry75PeriodNonsingular (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    (markedShort L.g₂ L.g₃).Nonsingular (℘[L] z) (℘'[L] z / 2) := by
  rw [nonsingular_iff']
  constructor
  · rw [equation_iff]
    simp only [markedShort]
    linear_combination (L.derivWeierstrassP_sq z hz) / 4
  · by_contra! h
    simp only [markedShort] at h
    apply entry75PeriodRegular L z hz
    · linear_combination h.2
    · linear_combination -2*h.1
#print axioms entry75PeriodNonsingular
end Q484.JointCrystal
