import Q484.HeightFull.DescendRingLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

theorem descendGroupIncl {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [Flat X.hom] [IsSeparated X.hom]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (iso : G ≅ (Over.pullback (descendTailBase i)).obj X)
    {J : Type} (c : schemeTorus K J ⟶ G) :
    ∀ᶠ j : actionRankIndex K in atTop,
      let Z := (Over.pullback (descendNext i j)).obj X
      let e := iso ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm
      (∃ (_ : GrpObj Z) (_ : IsCommMonObj Z), IsMonHom e.hom) ∧
      (letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
       letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
       letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) := (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
       ∃ incl : schemeTorus (actionRankRing (i ⊔ j)) J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (actionRankRing i) (actionRankRing (i ⊔ j)))))).obj X,
         c ≫ (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap (actionRankRing i) (actionRankRing (i ⊔ j))))) (Spec.map (CommRingCat.ofHom (algebraMap (actionRankRing (i ⊔ j)) K))) (Spec.map (CommRingCat.ofHom (algebraMap (actionRankRing i) K))) (descendNextComm i j)).symm).hom =
           torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (actionRankRing (i ⊔ j)) K)))).map incl) := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  refine (descendGroupTail i X iso c).mono ?_
  intro j hj
  refine ⟨hj.1, ?_⟩
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  exact descendTorusIncl (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) (J := J)
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left)) (descendNextComm i j)
    X (G := G) iso c (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2)

#print axioms descendGroupIncl
end Q484.HeightFull




