import Q484.Height.SchemeFibre
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
namespace Q484.Height
set_option maxHeartbeats 2000000

theorem actionProduct_finite {T : Scheme.{0}} {J : Type} [Finite J]
    (A : J → Over T) (h : ∀ j, LocallyOfFiniteType (A j).hom) :
    LocallyOfFiniteType (∏ᶜ A).hom := by
  let R : ObjectProperty (Over T) := fun Y => LocallyOfFiniteType Y.hom
  have : R.IsClosedUnderIsomorphisms := by
    constructor
    intro Y Z e hY
    change LocallyOfFiniteType Y.hom at hY
    have : IsIso e.inv.left := (Over.forget T).map_isIso e.inv
    change LocallyOfFiniteType Z.hom
    rw [← Over.w e.inv]
    infer_instance
  have : R.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨D,_⟩
    let e : limit D ≅ 𝟙_ (Over T) := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit D) isTerminalTensorUnit D.uniqueFromEmpty
    apply R.prop_of_iso e.symm
    change LocallyOfFiniteType (𝟙 T)
    infer_instance
  have : R.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨D,hD⟩
    let Y := D.obj ⟨WalkingPair.left⟩
    let Z := D.obj ⟨WalkingPair.right⟩
    let e : limit D ≅ Y ⊗ Z := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit D) (tensorProductIsBinaryProduct Y Z) (diagramIsoPair D)
    apply R.prop_of_iso e.symm
    have hY : LocallyOfFiniteType Y.hom := hD ⟨WalkingPair.left⟩
    have hZ : LocallyOfFiniteType Z.hom := hD ⟨WalkingPair.right⟩
    change LocallyOfFiniteType (pullback.fst Y.hom Z.hom ≫ Y.hom)
    infer_instance
  have : R.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact R.prop_of_isLimit_fan (productIsProduct A) h

theorem actionProduct_locallyOfFiniteType {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {G B : Over (Spec (.of K))} [LocallyOfFiniteType B.hom]
    {S : PairIndex I → Over (Spec (.of K))} (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    (hf : ∀ j, LocallyOfFiniteType (f j).left) : LocallyOfFiniteType G.hom := by
  have hS : ∀ j, LocallyOfFiniteType (S j).hom := by
    intro j
    rw [← Over.w (f j)]
    have := hf j
    infer_instance
  have hB := actionProduct_finite (fun _ : I => B) (fun _ => inferInstance)
  have ht : LocallyOfFiniteType ((fibreTupleArrow f).left ≫ (∏ᶜ fun _ : PairIndex I => B).hom) := by
    rw [Over.w]
    exact actionProduct_finite S hS
  have hu : LocallyOfFiniteType u.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (sq.map (Over.forget _)).flip
      (locallyOfFiniteType_of_comp (fibreTupleArrow f).left (∏ᶜ fun _ : PairIndex I => B).hom)
  rw [← Over.w u]
  infer_instance

#print axioms actionProduct_locallyOfFiniteType
end Q484.Height
