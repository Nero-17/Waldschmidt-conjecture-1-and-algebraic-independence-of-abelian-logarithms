import Q484.HeightFull.PicGeoGlue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
variable {S D D' : Scheme}

def picGeoGlueUnit (f : D ⟶ S) : Γ(S, ⊤)ˣ →* Γ(D, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

theorem picGeoGluePre (f : D ⟶ S) (k : D' ⟶ D)
    (g : PicGeoPt (𝔸(Unit; S) ↘ S) f) :
    picGeoAffine (k ≫ f) (picGeoPre k g) = k.appTop (picGeoAffine f g) := by
  change (k ≫ g.val).appTop _ = k.appTop (g.val.appTop _)
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem picGeoGlueUnit_comp (f : D ⟶ S) (k : D' ⟶ D) (w : Γ(S, ⊤)ˣ) :
    (↑(picGeoGlueUnit (k ≫ f) w) : Γ(D', ⊤)) = k.appTop ↑(picGeoGlueUnit f w) := by
  change (k ≫ f).appTop w.val = k.appTop (f.appTop w.val)
  rw [Scheme.Hom.comp_appTop]
  rfl

def picGeoGlueNat (u v : Γ(S, ⊤)ˣ) :
    PicGeoNat (𝔸(Unit; S) ↘ S) (𝔸(Unit; S) ↘ S) where
  ev f := picGeoGlueMap f (picGeoGlueUnit f u) (picGeoGlueUnit f v)
  natural := by
    intro D D' f k g
    let h := picGeoGlueMap f (picGeoGlueUnit f u) (picGeoGlueUnit f v) g
    refine congrArg Subtype.val (a₂ := picGeoPre k h)
      (a₁ := picGeoGlueMap (k ≫ f) (picGeoGlueUnit (k ≫ f) u)
        (picGeoGlueUnit (k ≫ f) v) (picGeoPre k g)) ?_
    apply (picGeoAffine (k ≫ f)).injective
    unfold h
    rw [picGeoGlueMap_coord, picGeoGluePre, picGeoGluePre, picGeoGlueMap_coord,
      ← map_div, ← map_div, picGeoGlueUnit_comp, map_mul]

theorem picGeoGlueIso (u v : Γ(S, ⊤)ˣ) :
    ∃ t : 𝔸(Unit; S) ≅ 𝔸(Unit; S), t.hom ≫ (𝔸(Unit; S) ↘ S) = (𝔸(Unit; S) ↘ S) ∧
      ∀ {D : Scheme} {f : D ⟶ S} (g : PicGeoPt (𝔸(Unit; S) ↘ S) f),
        g.val ≫ t.hom =
          (picGeoGlueMap f (picGeoGlueUnit f u) (picGeoGlueUnit f v) g).val :=
  picGeoIso (picGeoGlueNat u v)

#print axioms picGeoGlueIso
end
end Q484.HeightFull
