import Q484.HeightFull.PicIdealMilneRegular

namespace Q484.HeightFull
open Q484.Crystal Filter MvPolynomial
open scoped Classical

/-- Milne EC I.4.18–19 on the principal affine open D(Q₀Q₁).
The witness lies on the smooth source curve and both denominators are
nonzero there. Divisibility gives the target equation throughout the open.
Constant maps are allowed. -/
def PicIdealPrincipalExtension : Prop :=
  ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (P Q : Bool → MvPolynomial Bool ℂ),
    planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true) →
    (∃ x ∈ affineOpen W.toAffine, ∀ i, eval (affineCoords W.toAffine x) (Q i) ≠ 0) →
    ∃ g, picMilneTranslatedRegular W.toAffine g ∧ ∀ x y, onGraph W.toAffine P Q x y → g x = y

theorem picIdealMilneExtension (principal : PicIdealPrincipalExtension)
    (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    RankMilneExtension W (picMilneTranslatedRegular W.toAffine) := by
  letI : Infinite W.toAffine.Point := infinite_affine_points W.toAffine
  intro U hU h P Q graph
  have good : ∀ᶠ x in cofinite, x ∈ U := hU
  obtain ⟨x,hx⟩ := good.exists
  have dvd : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true) :=
    plane_dvd_cofinite W _ (good.mono fun z hz => planeCleared_of_onGraph W P Q (graph z hz))
  obtain ⟨g,hg,matchGraph⟩ := principal W P Q dvd
    ⟨x,(graph x hx).1,(graph x hx).2.1⟩
  exact ⟨g,hg,fun z hz => matchGraph z (h z) (graph z hz)⟩

#print axioms picIdealMilneExtension
end Q484.HeightFull
