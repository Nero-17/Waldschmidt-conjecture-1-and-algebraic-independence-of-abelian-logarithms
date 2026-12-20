import Q484.HeightFull.DescendRingLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 85000

theorem descendJoinArrows {C D : Type _} [Category C] [Category D] (F : C ⥤ D)
    {A B X : C} {T U G Y : D} (m : A ≅ B) (n : T ≅ U)
    (t : T ⟶ F.obj A) (q : F.obj B ≅ U) (r : F.obj X ≅ Y)
    (e : G ≅ Y) (c : T ⟶ G)
    (law : ∀ d : B ⟶ X, DescendTorusLaw F m n t q r e c d)
    (sq : ∃ d : B ⟶ X, F.map d ≫ r.hom = q.hom ≫ n.inv ≫ c ≫ e.hom) :
    ∃ a : A ⟶ X, c ≫ (e ≪≫ r.symm).hom = t ≫ F.map a := by
  obtain ⟨d,hd⟩ := sq
  exact ⟨m.hom ≫ d,law d hd⟩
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
       DescendInclAt (actionRankIn (i ⊔ j)) (torusLift (actionRankRing (i ⊔ j)) K J) Z e c) := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  refine (descendGroupTail i X iso c).mono ?_
  intro j hj
  refine ⟨hj.1, ?_⟩
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  exact descendJoinArrows (Over.pullback (descendTailBase (i ⊔ j)))
    (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J)
    (torusBaseChangeIso (actionRankRing i) K J)
    (torusLift (actionRankRing (i ⊔ j)) K J)
    (goodOpenIso (schemeTorus (actionRankRing i) J) _ _ _ (descendNextComm i j))
    (goodOpenIso X _ _ _ (descendNextComm i j)) iso c
    (descendTorusTransport (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) (J := J)
      (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
      (descendNextComm i j) X (G := G) iso c)
    (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2)

#print axioms descendGroupIncl
end Q484.HeightFull
