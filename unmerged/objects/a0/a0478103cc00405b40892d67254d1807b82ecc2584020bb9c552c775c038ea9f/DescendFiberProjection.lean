import Q484.HeightFull.DescendGlueBase
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem descendFiberProjection {K M S Y : Scheme.{0}} {B G : Over K}
    (π : G ⟶ B) (k : K ⟶ M) (u : S ⟶ M) (b : B.left ⟶ S) (hb : IsPullback b B.hom u k)
    (proj : Y ⟶ S) (iso : G ≅ (Over.pullback k).obj (Over.mk (proj ≫ u)))
    (h : iso.hom.left ≫ pullback.fst (proj ≫ u) k ≫ proj = π.left ≫ b) :
    ∃ e : B ≅ (Over.pullback k).obj (Over.mk u),
      e.hom.left ≫ pullback.fst u k = b ∧
      iso.hom ≫ (Over.pullback k).map (show Over.mk (proj ≫ u) ⟶ Over.mk u from Over.homMk proj rfl) = π ≫ e.hom := by
  let e : B ≅ (Over.pullback k).obj (Over.mk u) :=
    Over.isoMk hb.isoPullback hb.isoPullback_hom_snd
  have he : e.hom.left ≫ pullback.fst u k = b := hb.isoPullback_hom_fst
  let ρ : Over.mk (proj ≫ u) ⟶ Over.mk u := Over.homMk proj rfl
  have hr : ((Over.pullback k).map ρ).left ≫ pullback.fst u k =
      pullback.fst (proj ≫ u) k ≫ proj := pullback.lift_fst _ _ _
  refine ⟨e,he,?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (iso.hom.left ≫ ((Over.pullback k).map ρ).left) ≫ pullback.fst u k =
      (π.left ≫ e.hom.left) ≫ pullback.fst u k
    rw [Category.assoc,hr,h,Category.assoc,he]
  · exact (Over.w _).trans (Over.w _).symm

#print axioms descendFiberProjection
end Q484.HeightFull

