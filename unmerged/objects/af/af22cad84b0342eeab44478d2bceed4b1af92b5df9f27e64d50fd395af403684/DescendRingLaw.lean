import Q484.HeightFull.DescendGroupTail
import Q484.HeightFull.DescendTorusTransport
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 85000

abbrev DescendInclAt {S K J : Type} [CommRing S] [CommRing K] (b : S →+* K)
    (l : schemeTorus K J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj (schemeTorus S J))
    (Z : Over (Spec (.of S))) {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj Z)
    (c : schemeTorus K J ⟶ G) : Prop :=
  ∃ incl : schemeTorus S J ⟶ Z,
    c ≫ e.hom = l ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl

end Q484.HeightFull
