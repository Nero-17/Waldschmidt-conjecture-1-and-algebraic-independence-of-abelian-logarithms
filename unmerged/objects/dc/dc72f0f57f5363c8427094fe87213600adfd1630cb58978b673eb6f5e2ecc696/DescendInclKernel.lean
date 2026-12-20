import Q484.HeightFull.DescendGroupIncl
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

def descendInclKernel {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) 
    {I : Type} [Finite I] {Y : Over (Spec (.of S))}
    [GrpObj Y] [IsCommMonObj Y] {B : Over (Spec (.of K))} [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ a, IsMonHom (Pi.π (fun _ : I => B) a)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X ⟶ (∏ᶜ fun _ : I => Y))
    (d : B ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).obj Y) [hd : IsMonHom d.hom]
    (hp : ∀ a, (arrow ≫ Pi.π (fun _ : I => B) a) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm).hom ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).map (π ≫ Pi.π (fun _ : I => Y) a))
    :=
  let f := Classical.choose sq
  let ht := descendTorusTransport (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c f (Classical.choose_spec sq)
  letI := actionRankPi I Y
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))
  let e := iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm
  let incl := (torusBaseChangeIso R S J).hom ≫ f
  descendKernelGenericSquare F π incl 1 ker (torusBaseChangeIso S K J) e
    (Functor.Monoidal.εIso F) (actionRankPowerIso I d)
    (ht.trans (congrArg (fun t => t ≫ F.map incl) (torusBaseChangeIso_hom S K J).symm))
    ((descendProducts_iff arrow π e d).mp hp) (descendPowerOne I d)
#print axioms descendInclKernel
end Q484.HeightFull
