import Q484.HeightFull.N6Complement
import Q484.HeightFull.ActionRankLimit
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

def N6MilneComplement (L : Type) [Field L] : Prop :=
  ∀ (B C : AbelianVariety L) (i : C.variety ⟶ B.variety) [IsMonHom i],
    IsClosedImmersion i.left →
    ∃ (D : AbelianVariety L) (j : D.variety ⟶ B.variety) (_ : IsMonHom j),
      IsFinite ((fst C.variety D.variety ≫ i) * (snd C.variety D.variety ≫ j)).left ∧
      Surjective ((fst C.variety D.variety ≫ i) * (snd C.variety D.variety ≫ j)).left

variable [NumberField L]
theorem n6ComplementConnected (ext : ActionRankMilneExtension L) (C : AbelianVariety L) :
    GeometricallyConnected C.variety.hom := by
  apply ext C
  intro a ha R ring alg loc extR comp Y gr comm proper smooth conn d hd
  rw [← Over.w d.hom]
  apply (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
    d.hom.left _).mpr
  change GeometricallyConnected (pullback.snd Y.hom (Q484.Height.goodOpenSpec R L))
  infer_instance

theorem n6MilneComplement (ext : ActionRankMilneExtension L) (src : N6MilneComplement L) :
    ActionComplement L := by
  apply n6Complement
  intro B C i hi hc
  obtain ⟨D,j,hj,fin,sur⟩ := src B C i hc
  refine ⟨D,j,hj,?_,fin,sur⟩
  haveI := n6ComplementConnected ext C
  haveI := n6ComplementConnected ext D
  haveI : GeometricallyConnected (C.variety ⊗ D.variety).hom := by
    change GeometricallyConnected (pullback.fst C.variety.hom D.variety.hom ≫ C.variety.hom)
    exact GeometricallyConnected.comp _ _
  haveI : Smooth (C.variety ⊗ D.variety).hom := by
    change Smooth (pullback.fst C.variety.hom D.variety.hom ≫ C.variety.hom)
    infer_instance
  exact GeometricallyConnected.connectedSpace_of_subsingleton
    (pullback.snd (C.variety ⊗ D.variety).hom (fieldSpecMap L (AlgebraicClosure L)))

#print axioms n6MilneComplement
end Q484.HeightFull
