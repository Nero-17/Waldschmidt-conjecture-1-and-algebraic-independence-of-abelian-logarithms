import Q484.HeightFull.ActionSubSplit

namespace Q484.HeightFull
open Q484.Geometry CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

private theorem reducedClosed {Z : Scheme.{0}} (W : Closeds Z) :
    AlgebraicGeometry.IsReduced (vanishingIdeal W).subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (vanishingIdeal W).subschemeCover.openCover]
  intro U
  change Z.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(Z, U.1) ⧸ (vanishingIdeal W).ideal U)))
  apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem descendModel {L : Type} [Field L] (B : AbelianVariety L)
    (W : Set B.variety.left) (hW : IsClosed W) :
    ∃ (Y : Over (Spec (.of L))) (i : Y ⟶ B.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced Y.left ∧ Set.range i.left = W := by
  let I := vanishingIdeal (X := B.variety.left) ⟨W,hW⟩
  let Y := Over.mk (I.subschemeι ≫ B.variety.hom)
  let i : Y ⟶ B.variety := Over.homMk I.subschemeι rfl
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  exact ⟨Y,i,hi,reducedClosed ⟨W,hW⟩,I.range_subschemeι⟩

#print axioms descendModel
end Q484.HeightFull
