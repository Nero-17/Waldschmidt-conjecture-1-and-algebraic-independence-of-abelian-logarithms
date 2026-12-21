import Q484.HeightFull.PicTotalCharts
import Q484.HeightFull.PicGeoGlueAssemble

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S : Scheme.{0}}

theorem picTotalAffineCompat (U V : S.Opens)
    (w : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ) :
    picGeoGlueFirst U V ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι =
      (picGeoGlueSwap U V w ≫ picGeoGlueFirst V U) ≫
        (𝔸(Unit; V.toScheme) ↘ V.toScheme) ≫ V.ι := by
  have h := picGeoFirstBase U V (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  have g := picGeoGlueSwap_base U V w (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at g
  exact h.trans ((picGeoFirstBase V U (picGeoGlueSwap U V w)).trans g).symm

theorem picTotalAffineOverlap (U V : S.Opens) (x : 𝔸(Unit; U.toScheme))
    (h : ((𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι) x ∈ Set.range V.ι) :
    x ∈ Set.range (picGeoGlueFirst U V) := by
  rw [Scheme.Opens.range_ι] at h
  let p := (𝔸(Unit; U.toScheme) ↘ U.toScheme)
  let q : (U ⊓ V : S.Opens).toScheme := ⟨(p x).val, (p x).property, h⟩
  let f := S.homOfLE (show U ⊓ V ≤ U from inf_le_left)
  have he : p x = f q := by
    apply Subtype.ext
    change (p x).val = (f ≫ U.ι) q
    unfold f
    rw [Scheme.homOfLE_ι]
    rfl
  obtain ⟨y,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := f) x q he
  have sq := isPullback_map (n := Unit) f
  refine ⟨sq.isoPullback.inv y, ?_⟩
  change (sq.isoPullback.inv ≫ AffineSpace.map Unit f) y = x
  rw [IsPullback.isoPullback_inv_fst, hy]

theorem picTotalAffineSpace {J : Type} (U : J → S.Opens)
    (w : ∀ i j, Γ((U i ⊓ U j : S.Opens).toScheme, ⊤)ˣ)
    (diag : ∀ i, w i i = 1)
    (inv : ∀ i j, w j i = (inf_comm (U i) (U j) ▸ (w i j)⁻¹ :
      Γ((U j ⊓ U i : S.Opens).toScheme, ⊤)ˣ))
    (law : ∀ i j k, PicGeoUnitTriple (U i) (U j) (U k) (w i j) (w i k) (w j k)) :
    let D := (picGeoGlueData U w diag inv law).glue
    ∃ p : D.glued ⟶ S, ∀ i : J,
      IsPullback (𝔸(Unit; (U i).toScheme) ↘ (U i).toScheme) (D.ι i) (U i).ι p := by
  let D := (picGeoGlueData U w diag inv law).glue
  let proj := fun i : J => (𝔸(Unit; (U i).toScheme) ↘ (U i).toScheme)
  exact ⟨picTotalProjection D U proj (fun i j => picTotalAffineCompat _ _ (w i j)),
    picTotalChart D U proj (fun i j => picTotalAffineCompat _ _ (w i j))
      (fun i j => picTotalAffineOverlap (U i) (U j))⟩

#print axioms picTotalAffineSpace
end
end Q484.HeightFull
