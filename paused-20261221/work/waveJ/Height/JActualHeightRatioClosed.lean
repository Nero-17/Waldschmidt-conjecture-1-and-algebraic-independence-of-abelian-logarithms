import JActualHeightRatio
import JActualHeightGlue
open CategoryTheory AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem actualRatioClosed {I : Type} [DecidableEq I]
    (K : Type) [Field K] (a j : I) (h : j ≠ a) :
    actualChartOpen K a j := by
  apply actualChartOpen_of_ratio K a j h
  intro y
  have eq : HomogeneousLocalization.Away.isLocalizationElem (degree_X K a) (degree_X K j) =
      jtRatio K a ⟨j,h⟩ := by
    rw [HomogeneousLocalization.ext_iff_val]
    unfold HomogeneousLocalization.Away.isLocalizationElem jtRatio
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk]
    simp only [pow_one]
  let e := Proj.basicOpenIsoSpec (grading I K) (X a) (degree_X K a) (by decide)
  have comp : e.hom ≫ Proj.awayι (grading I K) (X a) (degree_X K a) (by decide) =
      (U K a).ι := by
    change e.hom ≫ e.inv ≫ (U K a).ι = _
    rw [Iso.hom_inv_id_assoc]
  have pre := Proj.awayι_preimage_basicOpen (𝒜 := grading I K)
    (degree_X K a) (by decide) (degree_X K j) (by decide)
  rw [eq] at pre
  change (U K a).ι y ∈ U K j ↔ e.hom y ∈ PrimeSpectrum.basicOpen (jtRatio K a ⟨j,h⟩)
  rw [← pre, ← comp]
  rfl
end Q484.Projection.ProjectiveChart
