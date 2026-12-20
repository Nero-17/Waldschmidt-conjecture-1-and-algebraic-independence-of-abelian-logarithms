import Q484.HeightFull.DescendInclKernel
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

def descendRawKernel {R K I J : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {Y X : Over (Spec (.of R))} {B G : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)} {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : X ⟶ (∏ᶜ fun _ : I => Y))
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (d : B ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      e.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map (π ≫ Pi.π (fun _ : I => Y) j))
    (hi : ∃ incl : schemeTorus R J ⟶ X,
      c ≫ e.hom = torusLift R K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map incl) :=
  Exists.imp (fun incl ht => And.intro ht (descendPowerKernel (R := R) (K := K)
    (I := I) (J := J) (X := X) (Y := Y) ker π incl e d hp ht)) hi

theorem descendFieldIncl {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) :
    ∃ incl : schemeTorus S J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X,
      c ≫ (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm).hom =
        torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).map incl := by
  obtain ⟨d,hd⟩ := sq
  exact ⟨(torusBaseChangeIso R S J).hom ≫ d, descendTorusTransport h w X iso c d hd⟩


def descendKernelApply {R S K J : Type} [CommRing R] [CommRing S] [Field K]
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

    (d : B ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm).hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).map (π ≫ Pi.π (fun _ : I => Y) j))
    :=
  descendRawKernel (R := S) (K := K) (I := I) (J := J)
    (X := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X) (Y := Y)
    ker π (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm) d hp
    (descendFieldIncl (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c sq)
#print axioms descendKernelApply
end Q484.HeightFull


