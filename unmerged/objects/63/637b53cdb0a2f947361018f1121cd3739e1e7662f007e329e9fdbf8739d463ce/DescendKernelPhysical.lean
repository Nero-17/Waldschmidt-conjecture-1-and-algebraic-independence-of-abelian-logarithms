import Q484.HeightFull.DescendKernelCoordinates
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 140000

def descendKernelPhysical {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [Flat X.hom] [IsSeparated X.hom]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (iso : G ≅ (Over.pullback (descendTailBase i)).obj X)
    {J : Type} (c : schemeTorus K J ⟶ G)  (j : actionRankIndex K)
    {I : Type} [Finite I] {Y : Over (Spec (.of (actionRankRing (i ⊔ j))))}
    [GrpObj Y] [IsCommMonObj Y] {B : Over (Spec (.of K))} [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ a, IsMonHom (Pi.π (fun _ : I => B) a)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : (Over.pullback (descendNext i j)).obj X ⟶ (∏ᶜ fun _ : I => Y))
    (d : B ≅ (Over.pullback (descendTailBase (i ⊔ j))).obj Y) [hd : IsMonHom d.hom]
    (hp : ∀ a, (arrow ≫ Pi.π (fun _ : I => B) a) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom ≫
      (Over.pullback (descendTailBase (i ⊔ j))).map (π ≫ Pi.π (fun _ : I => Y) a))
    (hsq : letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
           descendOverAt i (X := schemeTorus (actionRankRing i) J) (Y := X)
            ((torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ iso.hom) j) :=
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  letI : IsMonHom (show B ⟶ (Over.pullback (goodOpenSpec (actionRankRing (i ⊔ j)) K)).obj Y from d.hom) := hd
  descendKernelCoordinates (I := I) (Y := Y) (B := B) (arrow := arrow) (R := actionRankRing i) (S := actionRankRing (i ⊔ j)) (K := K) (J := J)
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left)) (descendNextComm i j)
    X (G := G) iso c (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hsq)
    ker π d hp
#print axioms descendKernelPhysical
end Q484.HeightFull

