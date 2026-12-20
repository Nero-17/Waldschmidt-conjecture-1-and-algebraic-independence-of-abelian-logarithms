import Q484.HeightFull.DescendRingLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 22000

section
variable {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]
theorem descendTorusPacked
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) :
    DescendInclAt (J := J) (S := S) (K := K) (G := G) (algebraMap S K) (torusLift S K J)
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X)
      (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm) c :=
  descendTorusIncl (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c sq
end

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
  exact descendTorusPacked (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) (J := J)
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left)) (descendNextComm i j)
    X (G := G) iso c (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2)

#print axioms descendGroupIncl
end Q484.HeightFull



