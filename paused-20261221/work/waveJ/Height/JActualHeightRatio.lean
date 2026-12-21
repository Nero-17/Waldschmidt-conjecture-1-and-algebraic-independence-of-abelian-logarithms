import JActualHeightOpen
open CategoryTheory AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actualChartOpen_of_ratio {I : Type} [DecidableEq I]
    (K : Type) [Field K] (a j : I) (h : j ≠ a)
    (ratio : ∀ y : (U K a).toScheme, (U K a).ι y ∈ U K j ↔
      (standardChartIso K a).hom y ∈ PrimeSpectrum.basicOpen (jtRatio K a ⟨j,h⟩)) :
    actualChartOpen K a j := by
  intro z
  rw [dif_neg h]
  have forward (y : (U K a).toScheme) :
      (U K a).ι y ∈ U K j ↔
        (jaaAffineIso K a).hom y ∈ PrimeSpectrum.basicOpen
          (X ⟨j,h⟩ : MvPolynomial {i : I // i ≠ a} K) := by
    change (U K a).ι y ∈ U K j ↔
      (standardChartIso K a).hom y ∈ PrimeSpectrum.basicOpen
        (jtChartMap K a (X ⟨j,h⟩))
    rw [jtChartMap_X]
    exact ratio y
  have hv := forward ((jaaAffineIso K a).inv z)
  have hid : (jaaAffineIso K a).hom ((jaaAffineIso K a).inv z) = z := by
    change ((jaaAffineIso K a).inv ≫ (jaaAffineIso K a).hom) z = z
    rw [Iso.inv_hom_id]
    rfl
  rw [hid] at hv
  exact hv

end Q484.Projection.ProjectiveChart
