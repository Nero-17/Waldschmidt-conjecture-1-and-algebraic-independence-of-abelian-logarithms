import Q484.Height.BernardiChartQ

namespace Q484.Height
open Filter Topology

theorem rankWeierstrassShift (W : WeierstrassCurve.Affine ℤ) (X Y : ℂ)
    (h : Y ^ 2 = 4 * X ^ 3 - (W.c₄ : ℂ)/12 * X - (W.c₆ : ℂ)/216) :
    let x := X - (((W.b₂ : ℚ)/12 : ℚ) : ℂ)
    let E := (bernardiCurve W).map (algebraMap ℚ ℂ)
    (Y/2)^2 = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
  simp only [bernardiCurve, WeierstrassCurve.map, eq_ratCast, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_ofNat]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆] at h
  push_cast at h
  linear_combination h / 4

theorem rankAnalyticWeierstrass (W : WeierstrassCurve.Affine ℤ) (X₀ Y₀ : ℂ → ℂ)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), Y₀ z ^ 2 = 4 * X₀ z ^ 3 -
      (W.c₄ : ℂ)/12 * X₀ z - (W.c₆ : ℂ)/216) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ),
      let x := X₀ z - (((W.b₂ : ℚ)/12 : ℚ) : ℂ)
      let E := (bernardiCurve W).map (algebraMap ℚ ℂ)
      (Y₀ z/2)^2 = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ :=
  h.mono fun z hz => rankWeierstrassShift W (X₀ z) (Y₀ z) hz

end Q484.Height

#print axioms Q484.Height.rankAnalyticWeierstrass
