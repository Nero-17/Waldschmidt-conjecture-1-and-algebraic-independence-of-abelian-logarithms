import Q484.HeightFull.PicIdealLongSource
import Q484.Unnumbered20.ShortLogChart
import Q484.Unnumbered20.ShortRay
import Q484.Unnumbered20.ShortPerturb
import Q484.Unnumbered20.ShortActualHom
import Q484.Unnumbered20.ShortInverse

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance shortPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankShortAddition (addition : rankAdditionSource) : rankShortAdditionSource := by
  intro W p hW
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  letI grp : IsTopologicalAddGroup (bernardiFibre W p) :=
    rankStandardTopologyGroup W p rfl (addition W p hW)
  intro S d
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,lift⟩ := rankAnalyticLift W (fun _ => rfl) p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz lift
  let j := algebraMap ℚ_[p.val] ℂ_[p.val]
  let D := bernardiChartMap (algebraMap ℚ ℂ_[p.val]) d
  let l := bernardiActualLog W p.val d
  letI := bernardi_curve_elliptic W hW ℂ_[p.val]
  have h1 : ((bernardiCurve W).map (algebraMap ℚ ℂ_[p.val])).a₁ = 0 := map_zero _
  have h3 : ((bernardiCurve W).map (algebraMap ℚ ℂ_[p.val])).a₃ = 0 := map_zero _
  have add := short_perturb_add D.germPoint D.germPoint_zero (short_ray_add p.val h1 h3 D)
  have inj := D.local_injective p.val D.germPoint D.germPoint_zero
    (D.germPoint_eventually p.val h1 h3)
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by
    simpa [j] using (continuous_algebraMap ℚ_[p.val] ℂ_[p.val]).tendsto 0
  have chart := short_log_chart W p.val ℂ_[p.val] hW d origin
    (shortActualHom W p.val hW ℂ_[p.val]) (fun h => shortActualHom_some W p.val hW ℂ_[p.val] h)
    (short_actual_inverse W p.val d origin)
  have law := short_log_pull (shortActualHom W p.val hW ℂ_[p.val]) (fun A => j (l A)) D.germPoint
    (hj.comp (bernardi_actual_log W p.val d origin).1) add inj chart
  change ∀ᶠ a : bernardiFibre W p × bernardiFibre W p in 𝓝 0, l (a.1+a.2) = l a.1 + l a.2
  filter_upwards [law] with a ha
  exact j.injective (ha.trans (map_add j _ _).symm)

theorem rankLongOfContinuousAddition (addition : rankAdditionSource) : rankLongSource :=
  rankLongFromShort addition (rankShortAddition addition)

#print axioms rankShortAddition
#print axioms rankLongOfContinuousAddition
end Q484.Height
