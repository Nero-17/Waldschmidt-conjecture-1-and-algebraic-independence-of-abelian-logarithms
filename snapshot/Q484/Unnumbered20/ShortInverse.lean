import Q484.HeightFull.RankAnalyticSquare

namespace Q484.Height
open Filter Topology Q484.Signed

theorem short_actual_inverse (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point] (origin : BernardiOrigin W p) :
    ∀ᶠ A in 𝓝 0, A ≠ 0 →
      let b := bernardiActualY W p A + ((W.a₁ : ℚ_[p])*bernardiActualX W p A + W.a₃)/2
      let a := bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
      a.t (bernardiActualLog W p d A)*b = -bernardiActualX W p A ∧
      a.w (bernardiActualLog W p d A)*b = -1 := by
  obtain ⟨w,hw,hs⟩ := rankAnalyticSquare W p origin
  have ht := bernardi_projective_t_tendsto W p origin.2.1 origin.2.2
  obtain ⟨_,hi⟩ := bernardi_chart_inverse p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d) ht hw
  filter_upwards [origin.1,hs,hi] with A hy h inv ha
  intro b a
  have hb : w A * b = -1 := h.2 ha
  have nb : b ≠ 0 := by
    intro e
    rw [e, mul_zero] at hb
    exact (neg_ne_zero.mpr one_ne_zero) hb.symm
  obtain ⟨et,ew⟩ := inv h.1
  exact ⟨(eq_div_iff nb).mp (et.trans (bernardi_projective_t W p _ _ (hy ha))),
    (congrArg (fun z => z * b) ew).trans hb⟩

#print axioms short_actual_inverse
end Q484.Height
