import Q484.HeightFull.PicGeoGlueData
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
variable {S D : Scheme}

theorem picGeoGlueMove_base (U V : S.Opens) (e : U = V)
    (w : Γ(U.toScheme, ⊤)ˣ) (a : D ⟶ 𝔸(Unit; U.toScheme)) :
    (a ≫ picGeoGlueMove U V e w) ≫ (𝔸(Unit; V.toScheme) ↘ V.toScheme) ≫ V.ι =
      a ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι := by
  subst V
  have h : picGeoGlueAut w ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) =
      (𝔸(Unit; U.toScheme) ↘ U.toScheme) := (picGeoGlueIso w 1).choose_spec.1
  change (a ≫ picGeoGlueAut w ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id, Category.assoc, ← Category.assoc (picGeoGlueAut w), h]

theorem picGeoGlueMove_coord (U V : S.Opens) (e : U = V)
    (w : Γ(U.toScheme, ⊤)ˣ) (a : D ⟶ 𝔸(Unit; U.toScheme)) :
    (a ≫ picGeoGlueMove U V e w).appTop (coord V.toScheme ()) =
      (a ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme)).appTop w.val *
        a.appTop (coord U.toScheme ()) := by
  subst V
  let f := a ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme)
  let g : PicGeoPt (𝔸(Unit; U.toScheme) ↘ U.toScheme) f := ⟨a, rfl⟩
  change (g.val ≫ picGeoGlueAut w ≫ 𝟙 _).appTop _ = _
  rw [Category.comp_id, picGeoGlueAut_eval w g]
  have h := picGeoGlueMap_coord f (picGeoGlueUnit f w) 1 g
  rw [div_one] at h
  exact h

theorem picGeoGlueSwap_base (U V : S.Opens)
    (w : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (a : D ⟶ 𝔸(Unit; (U ⊓ V : S.Opens).toScheme)) :
    (a ≫ picGeoGlueSwap U V w) ≫
      (𝔸(Unit; (V ⊓ U : S.Opens).toScheme) ↘ (V ⊓ U : S.Opens).toScheme) ≫
        (V ⊓ U : S.Opens).ι =
      a ≫ (𝔸(Unit; (U ⊓ V : S.Opens).toScheme) ↘ (U ⊓ V : S.Opens).toScheme) ≫
        (U ⊓ V : S.Opens).ι :=
  picGeoGlueMove_base _ _ (inf_comm U V) w a

theorem picGeoGlueSwap_coord (U V : S.Opens)
    (w : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (a : D ⟶ 𝔸(Unit; (U ⊓ V : S.Opens).toScheme)) :
    (a ≫ picGeoGlueSwap U V w).appTop (coord (V ⊓ U : S.Opens).toScheme ()) =
      (a ≫ (𝔸(Unit; (U ⊓ V : S.Opens).toScheme) ↘ (U ⊓ V : S.Opens).toScheme)).appTop w.val *
        a.appTop (coord (U ⊓ V : S.Opens).toScheme ()) :=
  picGeoGlueMove_coord _ _ (inf_comm U V) w a

#print axioms picGeoGlueSwap_base
#print axioms picGeoGlueSwap_coord
end
end Q484.HeightFull
