import Q484.Rank.BaseReduced
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem actualAffineCoordinateSmoothProduct {S : Scheme.{0}} (X Y : Over S)
    [Smooth X.hom] [Smooth Y.hom] : Smooth (X ⊗ Y).hom := by
  change Smooth (pullback.fst X.hom Y.hom ≫ X.hom)
  infer_instance

theorem actualAffineCoordinatePowers {K : Type} [Field K]
    (X : Over (Spec (.of K))) [Smooth X.hom] :
    IsReduced X.left ∧ IsReduced (X ⊗ X).left ∧ IsReduced ((X ⊗ X) ⊗ X).left := by
  haveI := actualAffineCoordinateSmoothProduct X X
  haveI := actualAffineCoordinateSmoothProduct (X ⊗ X) X
  exact ⟨Q484.Rank.reduced_smooth_scheme X.hom,
    Q484.Rank.reduced_smooth_scheme (X ⊗ X).hom,
    Q484.Rank.reduced_smooth_scheme ((X ⊗ X) ⊗ X).hom⟩

#print axioms actualAffineCoordinatePowers
end Q484.HeightFull
