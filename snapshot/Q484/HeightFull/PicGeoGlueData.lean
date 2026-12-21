import Q484.HeightFull.PicGeoGlueNat
import Q484.HeightFull.PicGeoGlueOpen
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
variable {S : Scheme}

def picGeoGlueAut (w : Γ(S, ⊤)ˣ) : 𝔸(Unit; S) ⟶ 𝔸(Unit; S) :=
  (picGeoGlueIso w 1).choose.hom

theorem picGeoGlueAut_eval (w : Γ(S, ⊤)ˣ) {D : Scheme} {f : D ⟶ S}
    (g : PicGeoPt (𝔸(Unit; S) ↘ S) f) :
    g.val ≫ picGeoGlueAut w =
      (picGeoGlueMap f (picGeoGlueUnit f w) 1 g).val := by
  simpa only [picGeoGlueAut, map_one] using (picGeoGlueIso w 1).choose_spec.2 g

theorem picGeoGlueAut_one :
    picGeoGlueAut (S := S) 1 = 𝟙 _ := by
  let f := (𝔸(Unit; S) ↘ S)
  let g : PicGeoPt f f := ⟨𝟙 _, Category.id_comp _⟩
  have h : picGeoGlueMap f (picGeoGlueUnit f 1) 1 g = g := by
    apply (picGeoAffine f).injective
    rw [picGeoGlueMap_coord, map_one, div_one, Units.val_one, one_mul]
  have e := picGeoGlueAut_eval 1 g
  rw [h] at e
  exact (Category.id_comp _).symm.trans e

theorem picGeoGlueAut_inv (w : Γ(S, ⊤)ˣ) :
    picGeoGlueAut w ≫ picGeoGlueAut w⁻¹ = 𝟙 _ := by
  let f := (𝔸(Unit; S) ↘ S)
  let g : PicGeoPt f f := ⟨𝟙 _, Category.id_comp _⟩
  have h : picGeoGlueMap f (picGeoGlueUnit f w⁻¹) 1
      (picGeoGlueMap f (picGeoGlueUnit f w) 1 g) = g := by
    rw [picGeoGlueMap_comp, ← map_mul, mul_inv_cancel, map_one, one_mul]
    apply (picGeoAffine f).injective
    rw [picGeoGlueMap_coord, div_one, Units.val_one, one_mul]
  calc
    _ = (g.val ≫ picGeoGlueAut w) ≫ picGeoGlueAut w⁻¹ := by
      change _ = (𝟙 _ ≫ _) ≫ _
      rw [Category.id_comp]
    _ = _ := by rw [picGeoGlueAut_eval, picGeoGlueAut_eval, h]

def picGeoGlueMove (U V : S.Opens) (e : U = V) (w : Γ(U.toScheme, ⊤)ˣ) :
    𝔸(Unit; U.toScheme) ⟶ 𝔸(Unit; V.toScheme) :=
  picGeoGlueAut w ≫ eqToHom (congrArg (fun W : S.Opens => 𝔸(Unit; W.toScheme)) e)

def picGeoGlueSwap (U V : S.Opens) (w : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ) :=
  picGeoGlueMove (U ⊓ V) (V ⊓ U) (inf_comm U V) w

theorem picGeoGlueSwap_diag (U : S.Opens) :
    picGeoGlueSwap U U 1 = 𝟙 _ := by
  change picGeoGlueAut (S := (U ⊓ U : S.Opens).toScheme) 1 ≫ 𝟙 _ = _
  rw [Category.comp_id, picGeoGlueAut_one]

theorem picGeoGlueMove_inv (U V : S.Opens) (e : U = V)
    (w : Γ(U.toScheme, ⊤)ˣ) (v : Γ(V.toScheme, ⊤)ˣ)
    (h : v = (e ▸ w⁻¹ : Γ(V.toScheme, ⊤)ˣ)) :
    picGeoGlueMove U V e w ≫ picGeoGlueMove V U e.symm v = 𝟙 _ := by
  subst V
  subst v
  change (picGeoGlueAut w ≫ 𝟙 _) ≫ (picGeoGlueAut w⁻¹ ≫ 𝟙 _) = _
  rw [Category.comp_id, Category.comp_id, picGeoGlueAut_inv]

theorem picGeoGlueSwap_inv (U V : S.Opens)
    (w : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (v : Γ((V ⊓ U : S.Opens).toScheme, ⊤)ˣ)
    (h : v = (inf_comm U V ▸ w⁻¹ : Γ((V ⊓ U : S.Opens).toScheme, ⊤)ˣ)) :
    picGeoGlueSwap U V w ≫ picGeoGlueSwap V U v = 𝟙 _ :=
  picGeoGlueMove_inv _ _ (inf_comm U V) w v h

#print axioms picGeoGlueSwap_inv
end
end Q484.HeightFull
