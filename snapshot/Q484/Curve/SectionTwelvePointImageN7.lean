import Q484.Curve.SectionTwelveFourDescent
import Q484.Curve.ModelMapEquivariant
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem sectionTwelvePointImageN7 (F : Type) [Field F] [CharZero F]
    {X Y : Over (Spec (.of ℚ))} (i : X ⟶ Y) (y : Over.mk (fieldSpecMap ℚ F) ⟶ Y) :
    (∃ x, x ≫ i = y) ↔
    ∃ x : fieldSource F ⟶ ambientBase X F,
      x ≫ (Over.pullback (fieldSpecMap ℚ F)).map i = ambientBasePoint y := by
  let D := Over.pullback (fieldSpecMap ℚ F)
  have nat (x : fieldSource F ⟶ ambientBase X F) :
      ambientForgetPoint (x ≫ D.map i) = ambientForgetPoint x ≫ i := by
    apply Over.OverMorphism.ext
    change (x.left ≫ (D.map i).left) ≫ pullback.fst _ _ = (x.left ≫ pullback.fst _ _) ≫ i.left
    rw [Category.assoc, show (D.map i).left ≫ pullback.fst Y.hom (fieldSpecMap ℚ F) =
      pullback.fst X.hom (fieldSpecMap ℚ F) ≫ i.left from pullback.lift_fst _ _ _,Category.assoc]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨ambientBasePoint x,?_⟩
    apply (ambientPointEquiv Y F).symm.injective
    change ambientForgetPoint (ambientBasePoint x ≫ D.map i) = ambientForgetPoint (ambientBasePoint (x ≫ i))
    rw [nat,show ambientForgetPoint (ambientBasePoint x) = x from (ambientPointEquiv X F).left_inv x]
    exact ((ambientPointEquiv Y F).left_inv (x ≫ i)).symm
  · rintro ⟨x,hx⟩
    refine ⟨ambientForgetPoint x,?_⟩
    rw [← nat]
    change x ≫ D.map i = ambientBasePoint y at hx
    rw [hx]
    exact (ambientPointEquiv Y F).left_inv y

#print axioms sectionTwelvePointImageN7
end Q484.Curve
