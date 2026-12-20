import Q484.HeightFull.DescendKernelApply
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

def descendKernelCoordinates {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) 
    {I : Type} [Finite I] {Y : Over (Spec (.of S))} {B : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X ⟶ (∏ᶜ fun _ : I => Y))

    (d : B ≅ (Over.pullback (goodOpenSpec S K)).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom ≫ (Over.pullback (goodOpenSpec S K)).map (π ≫ Pi.π (fun _ : I => Y) j))
    :=
  letI := actionRankPi I Y
  let e := iso ≪≫ (goodOpenIso X _ _ _ w).symm
  descendKernelSquareAt (X := X) (M := schemeTorus R J) w
    (torusBaseChangeIso R S J) (torusBaseChangeIso R K J) (torusBaseChangeIso S K J)
    (torusLift S K J) (torusBaseChangeIso_hom S K J) iso c
    (by rw [torusBaseChangeIso_hom, torusBaseChangeIso_hom]; exact descendTorusCoherence J h w)
    sq ker π 1 (actionRankPowerIso I d)
    ((descendProducts_iff arrow π e d).mp hp) (descendPowerOne I d)
#print axioms descendKernelCoordinates
end Q484.HeightFull
