import Q484.HeightFull.DescendRingLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 35000

theorem descendTorusSquareRaw {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (a : R →+* K) (b : S →+* K) (u : R →+* S)
    (h : ∀ x, b (u x) = a x)
    (w : Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom u) = Spec.map (CommRingCat.ofHom a))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj X)
    (c : schemeTorus K J ⟶ G) :
    letI : Algebra R K := a.toAlgebra
    letI : Algebra S K := b.toAlgebra
    descendSquare (X := schemeTorus R J) (Y := X) w ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom) →
      ∃ incl : schemeTorus S J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom u))).obj X,
        c ≫ (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
          torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl := by
  letI : Algebra R K := a.toAlgebra
  letI : Algebra S K := b.toAlgebra
  letI : Algebra R S := u.toAlgebra
  exact descendTorusIncl (R := R) (S := S) (K := K) (J := J) h w X iso c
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
  refine And.intro hj.1 ?_
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  have sq := descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2
  exact descendTorusSquareRaw (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) (J := J)
    (actionRankIn i) (actionRankIn (i ⊔ j)) (actionRankTransition (show i ≤ i ⊔ j from le_sup_left))
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
    (descendNextComm i j) X (G := G) iso c sq

#print axioms descendGroupIncl
end Q484.HeightFull
