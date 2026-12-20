import Q484.HeightFull.DescendTorusTransport
import Q484.HeightFull.DescendOverTriangle
import Q484.HeightFull.DescendKernelEnd
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 350000

theorem descendKernelTorus {K J : Type} [Field K] [NumberField K]
    (i j : actionRankIndex K)
    {X : Over (Spec (.of (actionRankRing i)))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus (actionRankRing i) J ⟶ X)
    (ht : letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
          c ≫ e.hom = torusLift (actionRankRing i) K J ≫
            (Over.pullback (descendTailBase i)).map incl) :
    letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
    letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
      (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
    let F := Over.pullback (descendNext i j)
    let u := (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J).hom ≫ F.map incl
    c ≫ (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom =
      torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (descendTailBase (i ⊔ j))).map u := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  refine descendTorusTransport (R := actionRankRing i) (S := actionRankRing (i ⊔ j))
    (K := K) (J := J) (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
    (descendNextComm i j) X e c ((Over.pullback (descendNext i j)).map incl) ?_
  have h : c ≫ e.hom = (torusBaseChangeIso (actionRankRing i) K J).hom ≫
      (Over.pullback (descendTailBase i)).map incl := by
    rw [torusBaseChangeIso_hom]
    exact ht
  have hh : (torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ e.hom =
      (Over.pullback (descendTailBase i)).map incl := by
    rw [h, Iso.inv_hom_id_assoc]
  exact (descendOverNatural (descendNextComm i j) incl).trans
    (congrArg (fun a => (goodOpenIso (schemeTorus (actionRankRing i) J) _ _ _
      (descendNextComm i j)).hom ≫ a) hh.symm)

#print axioms descendKernelTorus
end Q484.HeightFull
