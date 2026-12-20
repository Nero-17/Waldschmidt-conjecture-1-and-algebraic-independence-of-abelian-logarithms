import Q484.HeightFull.DescendKernelTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

theorem n6StageTorus {K J : Type} [Field K] [NumberField K]
    (i j : actionRankIndex K)
    {X : Over (Spec (.of (actionRankRing i)))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus (actionRankRing i) J ⟶ X)
    (ht : letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
          c ≫ e.hom = torusLift (actionRankRing i) K J ≫
            (Over.pullback (descendTailBase i)).map incl) :
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  c ≫ (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom =
    torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (descendTailBase (i ⊔ j))).map
      ((torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J).hom ≫
        (Over.pullback (descendNext i j)).map incl) :=
  by
    letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
    letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
    letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
      (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
    refine descendTorusTransport (R := actionRankRing i) (S := actionRankRing (i ⊔ j))
      (K := K) (J := J) (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
      (descendNextComm i j) X e c ((Over.pullback (descendNext i j)).map incl) ?_
    have h₀ : c ≫ e.hom = (torusBaseChangeIso (actionRankRing i) K J).hom ≫
        (Over.pullback (descendTailBase i)).map incl := ht
    erw [h₀, Iso.inv_hom_id_assoc]
    exact descendOverNatural (descendNextComm i j) incl

#print axioms n6StageTorus
end Q484.HeightFull

