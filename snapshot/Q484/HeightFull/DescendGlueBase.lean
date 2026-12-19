import Q484.HeightFull.DescendStageProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem descendGlueBase {K M R S : Scheme.{0}} (k : K ⟶ M) (β : M ⟶ R)
    (u : S ⟶ M) {Z : Over R} (s : S ⟶ Z.left)
    (hs : IsPullback u s β Z.hom) {B : Over K} (v : K ⟶ R) (hv : k ≫ β = v)
    (e : B ≅ (Over.pullback v).obj Z) :
    ∃ b : B.left ⟶ S, b ≫ u = B.hom ≫ k ∧ b ≫ s = e.hom.left ≫ pullback.fst Z.hom v ∧
      IsPullback b B.hom u k := by
  have he : e.hom.left ≫ pullback.snd Z.hom v = B.hom := Over.w e.hom
  have hw : (e.hom.left ≫ pullback.fst Z.hom v) ≫ Z.hom = B.hom ≫ v := by
    rw [Category.assoc,pullback.condition,← Category.assoc,he]
  have ht : (B.hom ≫ k) ≫ β = (e.hom.left ≫ pullback.fst Z.hom v) ≫ Z.hom := by
    rw [Category.assoc,hv,hw]
  let b := hs.lift _ _ ht
  have hu : b ≫ u = B.hom ≫ k := hs.lift_fst _ _ _
  have hz : b ≫ s = e.hom.left ≫ pullback.fst Z.hom v := hs.lift_snd _ _ _
  refine ⟨b,hu,hz,?_⟩
  apply IsPullback.of_right _ hu hs.flip
  rw [hz,hv]
  exact IsPullback.of_iso_pullback ⟨hw⟩ ((Over.forget K).mapIso e) rfl he

theorem descendGlueBaseIso {K M S Y : Scheme.{0}} {B G : Over K}
    (π : G ⟶ B) (k : K ⟶ M) (u : S ⟶ M) (b : B.left ⟶ S) (hb : IsPullback b B.hom u k)
    (proj : Y ⟶ S) (e : G.left ≅ pullback b proj) (he : e.hom ≫ pullback.fst b proj = π.left) :
    ∃ iso : G ≅ (Over.pullback k).obj (Over.mk (proj ≫ u)),
      iso.hom.left ≫ pullback.fst (proj ≫ u) k ≫ proj = π.left ≫ b := by
  have hw : π.left ≫ b = (e.hom ≫ pullback.snd b proj) ≫ proj := by
    rw [← he,Category.assoc,pullback.condition,Category.assoc]
  have h : IsPullback π.left (e.hom ≫ pullback.snd b proj) b proj :=
    IsPullback.of_iso_pullback ⟨hw⟩ e he rfl
  have H := h.flip.paste_vert hb
  rw [Over.w π] at H
  refine ⟨Over.isoMk H.isoPullback H.isoPullback_hom_snd,?_⟩
  change H.isoPullback.hom ≫ pullback.fst (proj ≫ u) k ≫ proj = _
  rw [← Category.assoc,H.isoPullback_hom_fst,hw]

#print axioms descendGlueBase
#print axioms descendGlueBaseIso
end Q484.HeightFull
