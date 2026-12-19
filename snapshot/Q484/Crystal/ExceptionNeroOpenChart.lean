import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

variable {L : Type} [Field L] {A : Over (Spec (CommRingCat.of L))}
    (V : WeierstrassCurve.Affine L) (D : A.left.Opens)
    (e : Over.mk (Spec.algebraMap L V.CoordinateRing) ≅ Over.mk (D.ι ≫ A.hom))

noncomputable def exceptionNeroOpenChart :
    Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A :=
  e.hom ≫ Over.homMk D.ι rfl

instance exceptionNeroOpenChart_isOpenImmersion :
    IsOpenImmersion (exceptionNeroOpenChart V D e).left := by
  change IsOpenImmersion (((Over.forget _).mapIso e).hom ≫ D.ι)
  infer_instance

theorem exceptionNeroOpenChart_range :
    Set.range (exceptionNeroOpenChart V D e).left = (D : Set A.left) := by
  change Set.range (e.hom.left ≫ D.ι) = _
  rw [← D.range_ι]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e.hom.left y, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨e.inv.left y, ?_⟩
    have h : e.inv.left ≫ e.hom.left = 𝟙 _ :=
      (Over.forget _).mapIso e |>.inv_hom_id
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e.inv.left e.hom.left, h]
    rfl

#print axioms exceptionNeroOpenChart_isOpenImmersion
#print axioms exceptionNeroOpenChart_range
end Q484.Crystal
