import Q484.Crystal.ExceptionNeroSpecPoints

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

namespace Q484.Crystal

universe u

/-- Reading a function on an affine rational point by pulling back its section. -/
theorem exceptionNeroSpecRead {L R : Type u} [Field L] [CommRing R] [Algebra L R]
    (p : 𝟙_ (Over (Spec (CommRingCat.of L))) ⟶ Over.mk (Spec.algebraMap L R))
    (r : R) :
    (exceptionNeroSpecPoints L R).symm p r =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom) r := by
  obtain ⟨f, rfl⟩ := (exceptionNeroSpecPoints L R).surjective p
  rw [Equiv.symm_apply_apply]
  change f r = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom) r
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

#print axioms exceptionNeroSpecRead

end Q484.Crystal
