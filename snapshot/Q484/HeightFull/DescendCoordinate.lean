import Q484.HeightFull.GoodOpenGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000

theorem descendCoordinate {S T V : Scheme.{0}} {a : V ⟶ S} {β : T ⟶ S} {k : V ⟶ T}
    (h : k ≫ β = a) {G B : Over V} {X : Over T} {Y : Over S}
    (q : G ⟶ B) (p : X ⟶ (Over.pullback β).obj Y)
    (e : G ≅ (Over.pullback k).obj X) (d : B ≅ (Over.pullback a).obj Y)
    (hp : e.hom.left ≫ pullback.fst X.hom k ≫ p.left ≫ pullback.fst Y.hom β =
      q.left ≫ d.hom.left ≫ pullback.fst Y.hom a) :
    q ≫ (d ≪≫ (goodOpenIso Y β k a h).symm).hom = e.hom ≫ (Over.pullback k).map p := by
  apply (cancel_mono (goodOpenIso Y β k a h).hom).mp
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  have hf : ((Over.pullback k).map p).left ≫ pullback.fst ((Over.pullback β).obj Y).hom k =
      pullback.fst X.hom k ≫ p.left := pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, goodOpenIso_fst]
    rw [← Category.assoc ((Over.pullback k).map p).left, hf, Category.assoc, hp]
  · exact (Over.w _).trans (Over.w _).symm

#print axioms descendCoordinate
end Q484.HeightFull
