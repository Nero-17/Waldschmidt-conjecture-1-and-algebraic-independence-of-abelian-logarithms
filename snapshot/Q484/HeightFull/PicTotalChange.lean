import Q484.HeightFull.PicGeoGlueAssemble

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S X T : Scheme.{0}}

/-- A vector represented in one open chart has the prescribed coordinate
in every other chart, for points over an arbitrary test scheme. -/
theorem picTotalChange (U V : S.Opens) (w : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (glue : picGeoGlueSwap U V w ≫ picGeoGlueFirst V U ≫ j = picGeoGlueFirst U V ≫ i)
    (x : T ⟶ (U ⊓ V : S.Opens).toScheme) (p : T ⟶ U.toScheme) (q : T ⟶ V.toScheme)
    (hp : x ≫ (U ⊓ V : S.Opens).ι = p ≫ U.ι)
    (hq : x ≫ (U ⊓ V : S.Opens).ι = q ≫ V.ι) (z : Γ(T, ⊤)) :
    homOfVector p (fun _ : Unit => z) ≫ i =
      homOfVector q (fun _ : Unit => x.appTop w.val * z) ≫ j := by
  let a := homOfVector x (fun _ : Unit => z)
  have hl : a ≫ picGeoGlueFirst U V = homOfVector p (fun _ : Unit => z) := by
    apply picGeoFirstExt
    · rw [picGeoFirstBase, ← Category.assoc, ← Category.assoc (homOfVector p _)]
      unfold a
      rw [homOfVector_over, homOfVector_over, hp]
    · rw [picGeoFirstCoord]
      unfold a
      rw [homOfVector_appTop_coord, homOfVector_appTop_coord]
  have hr : (a ≫ picGeoGlueSwap U V w) ≫ picGeoGlueFirst V U =
      homOfVector q (fun _ : Unit => x.appTop w.val * z) := by
    apply picGeoFirstExt
    · rw [picGeoFirstBase, picGeoGlueSwap_base, ← Category.assoc,
        ← Category.assoc (homOfVector q _)]
      unfold a
      rw [homOfVector_over, homOfVector_over, hq]
    · rw [picGeoFirstCoord, picGeoGlueSwap_coord]
      unfold a
      rw [homOfVector_over, homOfVector_appTop_coord, homOfVector_appTop_coord]
  rw [← hl, ← hr, Category.assoc, Category.assoc, Category.assoc, glue]

theorem picTotalZeroPre (U : S.Opens) (p : T ⟶ U.toScheme) :
    p ≫ homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) =
      homOfVector p (fun _ : Unit => 0) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, homOfVector_over, Category.comp_id, homOfVector_over]
  · intro a
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
      homOfVector_appTop_coord, map_zero]

#print axioms picTotalChange
#print axioms picTotalZeroPre
end
end Q484.HeightFull
