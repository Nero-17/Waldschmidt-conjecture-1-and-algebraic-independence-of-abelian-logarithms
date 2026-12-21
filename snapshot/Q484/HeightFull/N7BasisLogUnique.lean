import Q484.HeightFull.RankStopWaveLogUnique
import Q484.HeightFull.RankStop63JointAt
import Q484.Height.BernardiAnalyticIdentity

namespace Q484.HeightFull
open Q484.Height Q484.Signed Filter Topology
local instance basisLogPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem n7BasisLogUnique (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (addition : rankAdditionSource)
    {R R' : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (d' : SigmaFormalChart (bernardiCurve W) R')
    (q q' : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val]) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) →
    (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q' A = bernardiActualLog W p.val d' (bernardiActualPoint W p.val A)) → q' = q := by
  intro eq eq'
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  apply (rankStopWaveLogUnique W p hW addition d q eq).2 q'
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
  let D' := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d'
  have ta : Tendsto (bernardiActualPoint W p.val)
      (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) := tendsto_comap
  have tl := (bernardi_actual_log W p.val d' origin).1.comp ta
  have tt := (bernardi_projective_t_tendsto W p.val origin.2.1 origin.2.2).comp ta
  filter_upwards [eq', tl.eventually (bernardi_analytic_identity (bernardiAnalyticBuild D') D),
    tl.eventually (bernardiInverseT_spec p.val D).2.2.2,
    tt.eventually (bernardiInverseT_spec p.val D').2.2.1] with A hA hi hl hr
  rw [hA]
  have he := hi.1.symm.trans hr
  exact hl.symm.trans (congrArg (bernardiInverseT p.val D) he)

#print axioms n7BasisLogUnique
end Q484.HeightFull
