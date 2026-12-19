import Mathlib

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

namespace Q484.Crystal

universe u

/-- An affine point over the base is a section of the structure morphism. -/
noncomputable def exceptionNeroSpecPoints (L R : Type u) [Field L] [CommRing R]
    [Algebra L R] :
    (R →ₐ[L] L) ≃
      (𝟙_ (Over (Spec (CommRingCat.of L))) ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L R)))) := by
  have hid : Spec.algebraMap L L = 𝟙 (Spec (CommRingCat.of L)) := by
    apply Spec.map_eq_id.mpr
    rfl
  refine (Spec.homEquivAlgHom (R := L) (A := R) (B := L)).symm.trans ?_
  change _ ≃ (Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ Over.mk (Spec.algebraMap L R))
  refine ⟨fun f => Over.homMk f.1 (f.2.trans hid),
    fun g => ⟨g.left, (Over.w g).trans hid.symm⟩, ?_, ?_⟩
  · intro f
    exact Subtype.ext rfl
  · intro g
    apply Over.OverMorphism.ext
    rfl

#print axioms exceptionNeroSpecPoints

end Q484.Crystal
