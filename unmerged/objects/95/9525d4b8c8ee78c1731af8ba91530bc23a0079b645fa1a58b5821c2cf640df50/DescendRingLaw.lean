import Q484.HeightFull.DescendGroupTail
import Q484.HeightFull.DescendTorusTransport
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 85000

def DescendInclAt {S K J : Type} [CommRing S] [CommRing K] (b : S →+* K)
    (l : schemeTorus K J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj (schemeTorus S J))
    (Z : Over (Spec (.of S))) {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj Z)
    (c : schemeTorus K J ⟶ G) : Prop :=
  ∃ incl : schemeTorus S J ⟶ Z,
    c ≫ e.hom = l ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl

def DescendRingLaw {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (a : R →+* K) (b : S →+* K) (u : R →+* S)
    (q : schemeTorus K J ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj (schemeTorus R J))
    (l : schemeTorus K J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj (schemeTorus S J)) :
    Prop := ∀
    (w : Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom u) =
      Spec.map (CommRingCat.ofHom a))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj X)
    (c : schemeTorus K J ⟶ G),
    descendSquare (X := schemeTorus R J) (Y := X) w (q.inv ≫ c ≫ iso.hom) →
    ∃ incl : schemeTorus S J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom u))).obj X,
      c ≫ (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
        l ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl

theorem descendUseRingLaw {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (a : R →+* K) (b : S →+* K) (u : R →+* S)
    (q : schemeTorus K J ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj (schemeTorus R J))
    (l : schemeTorus K J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj (schemeTorus S J))
    (law : DescendRingLaw a b u q l)
    (w : Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom u) =
      Spec.map (CommRingCat.ofHom a))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj X)
    (c : schemeTorus K J ⟶ G) :
    descendSquare (X := schemeTorus R J) (Y := X) w (q.inv ≫ c ≫ iso.hom) →
    DescendInclAt b l ((Over.pullback (Spec.map (CommRingCat.ofHom u))).obj X)
      (iso ≪≫ (goodOpenIso X _ _ _ w).symm) c := law w X iso c

theorem descendAlgebraLaw {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x) :
    DescendRingLaw (algebraMap R K) (algebraMap S K) (algebraMap R S)
      (torusBaseChangeIso R K J) (torusLift S K J) := by
  intro w X G iso c
  exact descendTorusIncl (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c

theorem descendRingIncl {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (a : R →+* K) (b : S →+* K) (u : R →+* S)
    (h : ∀ x, b (u x) = a x) :
    letI : Algebra R K := a.toAlgebra
    letI : Algebra S K := b.toAlgebra
    DescendRingLaw a b u (torusBaseChangeIso R K J) (torusLift S K J) := by
  letI : Algebra R K := a.toAlgebra
  letI : Algebra R S := u.toAlgebra
  letI : Algebra S K := b.toAlgebra
  exact descendAlgebraLaw (R := R) (S := S) (K := K) (J := J) h

#print axioms descendRingIncl
end Q484.HeightFull

