import Q484.HeightFull.ActionPolarKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true

theorem picIdealAxis {K : Type} [Field K] {T B : Over (Spec (.of K))} [GrpObj B]
    (π : T ⟶ B) (inc : schemeTorus K Unit ⟶ T)
    (rigid : ∀ X : Over (Spec (.of K)),
      (X ⟶ schemeTorus K Unit) ≃ {y : X ⟶ T // y ≫ π = 1})
    (axis : ∀ X (z : X ⟶ schemeTorus K Unit), (rigid X z).val = z ≫ inc) :
    IsPullback inc (lineBase _) π 1 := by
  apply actionPolarPullback π inc
  · have h := (rigid _ (𝟙 (schemeTorus K Unit))).property
    rw [axis, Category.id_comp] at h
    exact h
  intro X y hy
  refine ⟨(rigid X).symm ⟨y,hy⟩, ?_, ?_⟩
  · change (rigid X).symm ⟨y,hy⟩ ≫ inc = y
    rw [← axis, Equiv.apply_symm_apply]
  intro z hz
  apply (rigid X).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext ((axis X z).trans hz)

#print axioms picIdealAxis
end Q484.HeightFull
