import Q484.HeightFull.ActionPolarRetract
import Q484.Geometry.MonHom
import Mathlib

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {L : Type} [Field L]

def N6ComplementSource (L : Type) [Field L] : Prop :=
  ∀ (B C : AbelianVariety L) (i : C.variety ⟶ B.variety) [IsMonHom i],
    IsClosedImmersion i.left →
    ∃ (D : AbelianVariety L) (j : D.variety ⟶ B.variety) (_ : IsMonHom j),
      ConnectedSpace ↥(pullback (C.variety ⊗ D.variety).hom
        (fieldSpecMap L (AlgebraicClosure L)) : Scheme) ∧
      IsFinite ((fst C.variety D.variety ≫ i) * (snd C.variety D.variety ≫ j)).left ∧
      Surjective ((fst C.variety D.variety ≫ i) * (snd C.variety D.variety ≫ j)).left

theorem n6Complement (src : N6ComplementSource L) : ActionComplement L := by
  intro B C i hi hc
  obtain ⟨D,j,hj,conn,fin,sur⟩ := src B C i hc
  have hs : Smooth (C.variety ⊗ D.variety).hom := by
    change Smooth (pullback.fst C.variety.hom D.variety.hom ≫ C.variety.hom)
    infer_instance
  have hp : IsProper (C.variety ⊗ D.variety).hom := by
    change IsProper (pullback.fst C.variety.hom D.variety.hom ≫ C.variety.hom)
    infer_instance
  let P : AbelianVariety L := { variety := C.variety ⊗ D.variety, connected := conn }
  refine ⟨D,P,j,hj,fst C.variety D.variety,?_,snd C.variety D.variety,?_,
    ⟨tensorProductIsBinaryProduct C.variety D.variety⟩,?_,fin,sur⟩
  · dsimp [P]; infer_instance
  · dsimp [P]; infer_instance
  · dsimp [P]
    apply isMonHom_of_additive
    intro T x y
    let f := (fst C.variety D.variety ≫ i) * (snd C.variety D.variety ≫ j)
    change (x.toMul * y.toMul) ≫ f = (x.toMul ≫ f) * (y.toMul ≫ f)
    unfold f
    rw [MonObj.comp_mul, MonObj.mul_comp, MonObj.mul_comp, MonObj.comp_mul, MonObj.comp_mul]
    exact mul_mul_mul_comm _ _ _ _

#print axioms n6Complement
end Q484.HeightFull

