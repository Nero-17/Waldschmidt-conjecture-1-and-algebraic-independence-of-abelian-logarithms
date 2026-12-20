import Q484.HeightFull.DescendInclKernel
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

theorem descendKernelAt {S V : Scheme.{0}} (F : Over S ⥤ Over V)
    {X Y T : Over S} {G B A : Over V}
    (π : X ⟶ Y) (o : Over.mk (𝟙 S) ⟶ Y)
    {c : A ⟶ G} {arrow : G ⟶ B} {z : Over.mk (𝟙 V) ⟶ B}
    (ker : IsPullback c (lineBase A) arrow z)
    (t : A ≅ F.obj T) (e : G ≅ F.obj X)
    (v : Over.mk (𝟙 V) ≅ F.obj (Over.mk (𝟙 S))) (d : B ≅ F.obj Y)
    (l : A ⟶ F.obj T) (hl : t.hom = l)
    (hp : arrow ≫ d.hom = e.hom ≫ F.map π)
    (hz : z ≫ d.hom = v.hom ≫ F.map o)
    (hi : ∃ incl : T ⟶ X, c ≫ e.hom = l ≫ F.map incl) :
    ∃ incl : T ⟶ X, c ≫ e.hom = l ≫ F.map incl ∧
      IsPullback (F.map incl) (F.map (lineBase T)) (F.map π) (F.map o) := by
  subst l
  obtain ⟨incl,ht⟩ := hi
  exact ⟨incl,ht,descendKernelGenericSquare F π incl o ker t e v d ht hp hz⟩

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
  descendKernelAt F π a ker (torusBaseChangeIso S K J) e
    (Functor.Monoidal.εIso F) d (torusLift S K J) (torusBaseChangeIso_hom S K J) hp hz hi
#print axioms descendKernelApply
end Q484.HeightFull
