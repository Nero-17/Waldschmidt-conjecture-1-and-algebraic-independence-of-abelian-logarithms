import Q484.HeightFull.DescendOverTriangle
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000

theorem descendProjectionTail {S T B : Scheme.{0}} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) {X Y : Over S} {G A : Over B}
    (π : X ⟶ Y) (arrow : G ⟶ A)
    (e : G ≅ (Over.pullback b).obj X) (d : A ≅ (Over.pullback b).obj Y)
    (hp : e.hom ≫ (Over.pullback b).map π = arrow ≫ d.hom) :
    (e ≪≫ (goodOpenIso X t k b h).symm).hom ≫
      (Over.pullback k).map ((Over.pullback t).map π) =
      arrow ≫ (d ≪≫ (goodOpenIso Y t k b h).symm).hom := by
  apply (cancel_mono (goodOpenIso Y t k b h).hom).mp
  rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, descendOverNatural h π, Category.assoc, Iso.inv_hom_id_assoc, hp,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

#print axioms descendProjectionTail
end Q484.HeightFull
