import Q484.HeightFull.DescendPowerOne
import Q484.HeightFull.DescendKernelGeneric
import Q484.HeightFull.DescendProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 180000

theorem descendPowerKernel {R K I J : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {Y X : Over (Spec (.of R))} {B G : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)} {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : X ⟶ (∏ᶜ fun _ : I => Y)) (incl : schemeTorus R J ⟶ X)
    (e : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      e.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ Pi.π (fun _ : I => Y) j))
    (ht : c ≫ e.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
    letI := actionRankPi I Y
    let F := Over.pullback (goodOpenSpec R K)
    IsPullback (F.map incl) (F.map (lineBase _)) (F.map π)
      (F.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y))) := by
  letI := actionRankPi I Y
  let F := Over.pullback (goodOpenSpec R K)
  refine descendKernelGenericSquare F π incl 1 ker (torusBaseChangeIso R K J) e
    (Functor.Monoidal.εIso F) (actionRankPowerIso I d) ?_
    ((descendProducts_iff arrow π e d).mp hp) (descendPowerOne I d)
  rw [torusBaseChangeIso_hom]
  exact ht

#print axioms descendPowerKernel
end Q484.HeightFull
