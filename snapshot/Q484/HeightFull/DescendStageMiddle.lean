import Q484.HeightFull.DescendSectionInitial
import Q484.HeightFull.DescendKernelPhysical
import Q484.HeightFull.DescendKernelMon
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000

theorem descendStageMiddleMon {S T U B : Scheme.{0}} {β : T ⟶ S} {k : B ⟶ T} {b : B ⟶ S}
    (h : k ≫ β = b) {u : U ⟶ T} {l : B ⟶ U} (hl : l ≫ u = k)
    {Y : Over S} [GrpObj Y] {A : Over B} [GrpObj A]
    (d : A ≅ (Over.pullback b).obj Y) [IsMonHom d.hom] :
    IsMonHom ((d ≪≫ (goodOpenIso Y β k _ h).symm) ≪≫
      (goodOpenIso ((Over.pullback β).obj Y) u l k hl).symm).hom := by
  have := descendKernelMon h Y
  have hmon := descendKernelMon hl ((Over.pullback β).obj Y)
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

set_option maxHeartbeats 100000
set_option pp.proofs false
def descendStageMiddle {R K I J : Type} [CommRing R] [Field K] [NumberField K]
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
  descendKernelPhysical i X e c j (I := I) (B := B) (arrow := arrow) (hd := descendStageMiddleMon h (descendNextComm i j) d)
    (Y := (Over.pullback (descendNext i j)).obj ((Over.pullback β).obj Y)) ker
    ((Over.pullback (descendNext i j)).map (π ≫ (descendPowerStage β I Y).inv) ≫
      (descendProducts (descendNext i j) I ((Over.pullback β).obj Y)).inv)
    ((d ≪≫ (goodOpenIso Y β _ _ h).symm) ≪≫
      (goodOpenIso ((Over.pullback β).obj Y) _ _ _ (descendNextComm i j)).symm)
    (descendSectionProjection h arrow π e d hp (descendNext i j)
      (descendTailBase (i ⊔ j)) (descendNextComm i j)) hsq

#print axioms descendStageMiddle
end Q484.HeightFull
