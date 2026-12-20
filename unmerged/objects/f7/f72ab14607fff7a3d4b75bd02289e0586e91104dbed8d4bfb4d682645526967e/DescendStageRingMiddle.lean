import Q484.HeightFull.DescendStageRingKernel
import Q484.HeightFull.DescendStageMiddle
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000

def descendStageRingMiddle {R K I J : Type} [CommRing R] [Field K] [NumberField K]
    [Algebra R K] [Finite I] (i j : actionRankIndex K)
    {β : Spec (.of (actionRankRing i)) ⟶ Spec (.of R)}
    (h : descendTailBase i ≫ β = goodOpenSpec R K)
    {X : Over (Spec (.of (actionRankRing i)))} [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [Flat X.hom] [IsSeparated X.hom]
    {Y : Over (Spec (.of R))} [GrpObj Y] [IsCommMonObj Y]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ a, IsMonHom (Pi.π (fun _ : I => B) a)]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B))
    (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom]
    (hp : e.hom.left ≫ pullback.fst X.hom (descendTailBase i) ≫ π.left ≫
        pullback.snd β (∏ᶜ fun _ : I => Y).hom =
      arrow.left ≫ (actionRankPowerIso I d).hom.left ≫
        pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K))
    (c : schemeTorus K J ⟶ G) (ker : IsPullback c (lineBase _) arrow 1)
    (hsq : letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
           descendOverAt i (X := schemeTorus (actionRankRing i) J) (Y := X)
            ((torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ e.hom) j) :=
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  @descendStageRingKernel (actionRankRing i) (actionRankRing (i ⊔ j)) K J _ _ _ _ _ _
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
    (descendNext i j) (descendTailBase (i ⊔ j)) (descendTailBase i) (descendNextComm i j)
    rfl rfl rfl (torusBaseChangeIso (actionRankRing i) K J) (torusLift (actionRankRing (i ⊔ j)) K J)
    HEq.rfl HEq.rfl X G e c (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hsq)
    I _
    ((Over.pullback (descendNext i j)).obj ((Over.pullback β).obj Y)) B _ _ _ _ _ arrow ker
    ((Over.pullback (descendNext i j)).map (π ≫ (descendPowerStage β I Y).inv) ≫
      (descendProducts (descendNext i j) I ((Over.pullback β).obj Y)).inv)
    ((d ≪≫ (goodOpenIso Y β _ _ h).symm) ≪≫
      (goodOpenIso ((Over.pullback β).obj Y) _ _ _ (descendNextComm i j)).symm)
    (descendStageMiddleMon h (descendNextComm i j) d)
    (descendSectionProjection h arrow π e d hp (descendNext i j)
      (descendTailBase (i ⊔ j)) (descendNextComm i j))

#print axioms descendStageRingMiddle
end Q484.HeightFull
