import Q484.HeightFull.DescendRingLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 40000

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
      (let : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
       ∃ incl : schemeTorus (actionRankRing (i ⊔ j)) J ⟶ Z, c ≫ e.hom = torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (descendTailBase (i ⊔ j))).map incl) := by
  let : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  refine (descendGroupTail i X iso c).mono ?_
  intro j hj
  refine ⟨hj.1, ?_⟩
  let : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  let : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  have sq := descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2
  obtain ⟨d,hd⟩ := sq
  refine ⟨(torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J).hom ≫ d, ?_⟩
  exact descendTorusGlue (Over.pullback (descendTailBase (i ⊔ j)))
    (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J)
    (torusBaseChangeIso (actionRankRing i) K J)
    (torusLift (actionRankRing (i ⊔ j)) K J)
    (goodOpenIso (schemeTorus (actionRankRing i) J) (descendNext i j) (descendTailBase (i ⊔ j)) (descendTailBase i) (descendNextComm i j))
    (goodOpenIso X (descendNext i j) (descendTailBase (i ⊔ j)) (descendTailBase i) (descendNextComm i j)) iso c d
    (torusLift (actionRankRing i) (actionRankRing (i ⊔ j)) J)
    (torusLift (actionRankRing i) K J)
    (torusBaseChangeIso_hom _ _ _) (torusBaseChangeIso_hom _ _ _)
    (descendTorusCoherence (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) J
      (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left)) (descendNextComm i j)) hd

#print axioms descendGroupIncl
end Q484.HeightFull
