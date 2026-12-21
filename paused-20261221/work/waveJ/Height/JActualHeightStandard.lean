import JActualHeightOpen
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Height.SegreChart
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actualChartOpen_of_standard
    {I : Type} [DecidableEq I] (K : Type) [Field K] (a j : I)
    (hstd : ∀ (h : j ≠ a) (z : PrimeSpectrum (chartRing K a)),
      ((standardChartIso K a).inv ≫ (U K a).ι) z ∈ U K j ↔
        z ∈ PrimeSpectrum.basicOpen (jyChartEquiv K a (X ⟨j, h⟩))) :
    actualChartOpen K a j := by
  by_cases h : j = a
  · subst j
    exact actualChartOpen_self K a
  intro z
  rw [dif_neg h]
  let f := CommRingCat.ofHom (jyChartEquiv K a).symm.toRingHom
  change ((standardChartIso K a).inv ≫ (U K a).ι) ((Spec.map f) z) ∈ U K j ↔ _
  rw [hstd h ((Spec.map f) z)]
  change (jyChartEquiv K a).symm (jyChartEquiv K a (X ⟨j, h⟩)) ∉ z.asIdeal ↔
    X ⟨j, h⟩ ∉ z.asIdeal
  rw [(jyChartEquiv K a).symm_apply_apply]
end Q484.Projection.ProjectiveChart
