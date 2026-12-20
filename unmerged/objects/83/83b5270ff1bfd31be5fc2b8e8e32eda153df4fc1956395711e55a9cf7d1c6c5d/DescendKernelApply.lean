import Q484.HeightFull.DescendInclKernel
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

def descendKernelApply {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) 
    {Y : Over (Spec (.of S))} {B : Over (Spec (.of K))}
    {arrow : G ⟶ B} {z : Over.mk (𝟙 _) ⟶ B}
    (ker : IsPullback c (lineBase _) arrow z)
    (π : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X ⟶ Y)
    (a : Over.mk (𝟙 _) ⟶ Y)
    (d : B ≅ (Over.pullback (goodOpenSpec S K)).obj Y)
    (hp : arrow ≫ d.hom = (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom ≫ (Over.pullback (goodOpenSpec S K)).map π)
    (hz : z ≫ d.hom = (Functor.Monoidal.εIso (Over.pullback (goodOpenSpec S K))).hom ≫ (Over.pullback (goodOpenSpec S K)).map a) :=
  let F := Over.pullback (goodOpenSpec S K)
  let e := iso ≪≫ (goodOpenIso X _ _ _ w).symm
  let hi := descendTorusIncl (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c sq
  let incl := Classical.choose hi
  let ht := Classical.choose_spec hi
  And.intro ht (descendKernelGenericSquare F π incl a ker (torusBaseChangeIso S K J) e
    (Functor.Monoidal.εIso F) d
    (ht.trans (congrArg (fun t => t ≫ F.map incl) (torusBaseChangeIso_hom S K J).symm))
    hp hz)
#print axioms descendKernelApply
end Q484.HeightFull
