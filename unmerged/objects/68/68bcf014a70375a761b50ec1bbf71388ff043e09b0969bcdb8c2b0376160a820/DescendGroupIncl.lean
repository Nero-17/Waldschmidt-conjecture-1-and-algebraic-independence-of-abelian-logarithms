import Q484.HeightFull.DescendRingLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 35000

theorem descendInclOfSquare {S T B : Scheme.{0}} {X Y : Over S} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) {A : Over T} {D G : Over B}
    (m : A ≅ (Over.pullback t).obj X) (n : D ≅ (Over.pullback b).obj X)
    (l : D ⟶ (Over.pullback k).obj A)
    (e : G ≅ (Over.pullback b).obj Y) (c : D ⟶ G)
    (a : A ⟶ (Over.pullback t).obj X) (d0 : D ⟶ (Over.pullback b).obj X)
    (ha : m.hom = a) (hd0 : n.hom = d0)
    (coh : (l ≫ (Over.pullback k).map a) ≫ (goodOpenIso X t k b h).hom = d0)
    (sq : descendSquare (X := X) (Y := Y) h (n.inv ≫ c ≫ e.hom)) :
    ∃ a : A ⟶ (Over.pullback t).obj Y,
      c ≫ (e ≪≫ (goodOpenIso Y t k b h).symm).hom = l ≫ (Over.pullback k).map a := by
  obtain ⟨d,hd⟩ := sq
  exact ⟨m.hom ≫ d, descendTorusGlue (Over.pullback k) m n l (goodOpenIso X t k b h)
    (goodOpenIso Y t k b h) e c d a d0 ha hd0 coh hd⟩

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
       ∃ incl : schemeTorus (actionRankRing (i ⊔ j)) J ⟶ Z, c ≫ e.hom = torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (descendTailBase (i ⊔ j))).map incl) := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  refine (descendGroupTail i X iso c).mono ?_
  intro j hj
  refine ⟨hj.1, ?_⟩
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  refine descendInclOfSquare (X := schemeTorus (actionRankRing i) J) (Y := X)
    (descendNextComm i j) (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J)
    (torusBaseChangeIso (actionRankRing i) K J) (torusLift (actionRankRing (i ⊔ j)) K J)
    iso c (torusLift (actionRankRing i) (actionRankRing (i ⊔ j)) J) (torusLift (actionRankRing i) K J)
    (torusBaseChangeIso_hom _ _ _) (torusBaseChangeIso_hom _ _ _) ?_ (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2)

  exact descendTorusCoherence (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) J
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left)) (descendNextComm i j)

#print axioms descendGroupIncl
end Q484.HeightFull

