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

theorem descendKernelSquareAt {S T V : Scheme.{0}} {X M : Over S} {b : V ⟶ S} {u : T ⟶ S} {k : V ⟶ T}
    (w : k ≫ u = b) {A : Over T} {C G : Over V}
    (m : A ≅ (Over.pullback u).obj M) (n : C ≅ (Over.pullback b).obj M)
    (t : C ≅ (Over.pullback k).obj A)
    (l : C ⟶ (Over.pullback k).obj A) (hl : t.hom = l)
    (e : G ≅ (Over.pullback b).obj X) (c : C ⟶ G)
    (coh : (l ≫ (Over.pullback k).map m.hom) ≫ (goodOpenIso M u k b w).hom = n.hom)
    (sq : descendSquare (X := M) (Y := X) w (n.inv ≫ c ≫ e.hom))
    {Y : Over T} {B : Over V} {arrow : G ⟶ B} {z : Over.mk (𝟙 _) ⟶ B}
    (ker : IsPullback c (lineBase _) arrow z)
    (π : (Over.pullback u).obj X ⟶ Y) (a : Over.mk (𝟙 _) ⟶ Y)
    (d : B ≅ (Over.pullback k).obj Y)
    (hp : arrow ≫ d.hom = (e ≪≫ (goodOpenIso X u k b w).symm).hom ≫ (Over.pullback k).map π)
    (hz : z ≫ d.hom = (Functor.Monoidal.εIso (Over.pullback k)).hom ≫ (Over.pullback k).map a) :
    ∃ incl : A ⟶ (Over.pullback u).obj X, c ≫ (e ≪≫ (goodOpenIso X u k b w).symm).hom = l ≫ (Over.pullback k).map incl ∧
      IsPullback ((Over.pullback k).map incl) ((Over.pullback k).map (lineBase A)) ((Over.pullback k).map π) ((Over.pullback k).map a) := by
  apply descendKernelAt (Over.pullback k) π a ker t (e ≪≫ (goodOpenIso X u k b w).symm) (Functor.Monoidal.εIso _) d l hl hp hz
  obtain ⟨f,hf⟩ := sq
  exact ⟨m.hom ≫ f, descendTorusGlue (Over.pullback k) m n l (goodOpenIso M u k b w)
    (goodOpenIso X u k b w) e c f m.hom n.hom rfl rfl coh hf⟩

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
  descendKernelSquareAt (X := X) (M := schemeTorus R J) w
    (torusBaseChangeIso R S J) (torusBaseChangeIso R K J) (torusBaseChangeIso S K J)
    (torusLift S K J) (torusBaseChangeIso_hom S K J) iso c
    (by rw [torusBaseChangeIso_hom, torusBaseChangeIso_hom]; exact descendTorusCoherence J h w)
    sq ker π a d hp hz
#print axioms descendKernelApply
end Q484.HeightFull
