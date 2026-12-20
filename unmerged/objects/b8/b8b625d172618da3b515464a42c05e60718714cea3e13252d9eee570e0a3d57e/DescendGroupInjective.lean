import Q484.HeightFull.DescendOverTriangle

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem descendFlatTensor {S : Scheme.{0}} (X Y : Over S)
    [Flat X.hom] [Flat Y.hom] : Flat (X ⊗ Y).hom := by
  change Flat (pullback.fst X.hom Y.hom ≫ X.hom)
  infer_instance

theorem descendGroupInjective {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing j)))) [Flat X.hom] [IsSeparated X.hom] :
    let F := Over.pullback (descendTailBase j)
    Function.Injective (F.map : (X ⟶ X) → _) ∧
    Function.Injective (F.map : ((𝟙_ (Over (Spec (.of (actionRankRing j)))) ⊗ X) ⟶ X) → _) ∧
    Function.Injective (F.map : ((X ⊗ 𝟙_ (Over (Spec (.of (actionRankRing j))))) ⟶ X) → _) ∧
    Function.Injective (F.map : ((X ⊗ X) ⟶ X) → _) ∧
    Function.Injective (F.map : (((X ⊗ X) ⊗ X) ⟶ X) → _) := by
  let E := 𝟙_ (Over (Spec (.of (actionRankRing j))))
  haveI : Flat E.hom := by
    change Flat (𝟙 (Spec (.of (actionRankRing j))))
    infer_instance
  haveI : Flat (E ⊗ X).hom := descendFlatTensor E X
  haveI : Flat (X ⊗ E).hom := descendFlatTensor X E
  haveI : Flat (X ⊗ X).hom := descendFlatTensor X X
  haveI : Flat ((X ⊗ X) ⊗ X).hom := descendFlatTensor (X ⊗ X) X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b h
    exact descendOverMapEqual j h

#print axioms descendGroupInjective
end Q484.HeightFull
