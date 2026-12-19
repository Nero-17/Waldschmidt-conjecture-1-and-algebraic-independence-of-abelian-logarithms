import Q484.HeightFull.PicGeoGlueCompose
import Q484.HeightFull.PicGeoGlueNat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {S : Scheme.{0}}

theorem picTotalPullLaw (U V W A B C : S.Opens)
    (u : Γ((A ⊓ B : S.Opens).toScheme, ⊤)ˣ)
    (v : Γ((A ⊓ C : S.Opens).toScheme, ⊤)ˣ)
    (w : Γ((B ⊓ C : S.Opens).toScheme, ⊤)ˣ)
    (law : PicGeoUnitTriple A B C u v w) (t : S ⟶ S)
    (a : (U ⊓ V : S.Opens).toScheme ⟶ (A ⊓ B : S.Opens).toScheme)
    (b : (U ⊓ W : S.Opens).toScheme ⟶ (A ⊓ C : S.Opens).toScheme)
    (c : (V ⊓ W : S.Opens).toScheme ⟶ (B ⊓ C : S.Opens).toScheme)
    (ha : a ≫ (A ⊓ B : S.Opens).ι = (U ⊓ V : S.Opens).ι ≫ t)
    (hb : b ≫ (A ⊓ C : S.Opens).ι = (U ⊓ W : S.Opens).ι ≫ t)
    (hc : c ≫ (B ⊓ C : S.Opens).ι = (V ⊓ W : S.Opens).ι ≫ t) :
    PicGeoUnitTriple U V W (picGeoGlueUnit a u) (picGeoGlueUnit b v) (picGeoGlueUnit c w) := by
  intro T x y z ex ez
  have h := law (x ≫ a) (y ≫ b) (z ≫ c)
    (by rw [Category.assoc, Category.assoc, ha, hb, ← Category.assoc, ex, Category.assoc])
    (by rw [Category.assoc, Category.assoc, hc, ha, ← Category.assoc, ez, Category.assoc])
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h

theorem picTotalDivLaw (U V W : S.Opens)
    (u a : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (v b : Γ((U ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (w c : Γ((V ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (hl : PicGeoUnitTriple U V W u v w) (hr : PicGeoUnitTriple U V W a b c) :
    PicGeoUnitTriple U V W (u / a) (v / b) (w / c) := by
  intro T x y z ex ez
  have h : picGeoGlueUnit z w * picGeoGlueUnit x u = picGeoGlueUnit y v :=
    Units.ext (hl x y z ex ez)
  have g : picGeoGlueUnit z c * picGeoGlueUnit x a = picGeoGlueUnit y b :=
    Units.ext (hr x y z ex ez)
  have e : picGeoGlueUnit z (w / c) * picGeoGlueUnit x (u / a) = picGeoGlueUnit y (v / b) := by
    rw [map_div, map_div, map_div, div_mul_div_comm, h, g]
  exact congrArg Units.val e

#print axioms picTotalPullLaw
#print axioms picTotalDivLaw
end
end Q484.HeightFull
