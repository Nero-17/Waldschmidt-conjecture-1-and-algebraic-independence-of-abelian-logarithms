import Q484.HeightFull.PicGeoApply
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {S D : Scheme} (f : D ⟶ S)
def picGeoGlueScale (u v : Γ(D, ⊤)ˣ) : Γ(D, ⊤) ≃ Γ(D, ⊤) where
  toFun t := ↑(u / v) * t
  invFun t := ↑(v / u) * t
  left_inv t := by dsimp only; rw [← mul_assoc, ← Units.val_mul, div_mul_div_cancel, div_self', Units.val_one, one_mul]
  right_inv t := by dsimp only; rw [← mul_assoc, ← Units.val_mul, div_mul_div_cancel, div_self', Units.val_one, one_mul]

def picGeoGlueMap (u v : Γ(D, ⊤)ˣ) :=
  ((picGeoAffine f).trans (picGeoGlueScale u v)).trans (picGeoAffine f).symm

theorem picGeoGlueMap_coord (u v : Γ(D, ⊤)ˣ) (z) :
    picGeoAffine f (picGeoGlueMap f u v z) = ↑(u / v) * picGeoAffine f z := by
  simp only [picGeoGlueMap, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem picGeoGlueMap_comp (u v a b : Γ(D, ⊤)ˣ) (z) :
    picGeoGlueMap f a b (picGeoGlueMap f u v z) = picGeoGlueMap f (u*a) (v*b) z := by
  apply (picGeoAffine f).injective
  rw [picGeoGlueMap_coord, picGeoGlueMap_coord, picGeoGlueMap_coord,
    ← mul_assoc, ← Units.val_mul, mul_comm (a / b), div_mul_div_comm]

theorem picGeoGlueMap_zero (u v : Γ(D, ⊤)ˣ) :
    picGeoGlueMap f u v ((picGeoAffine f).symm 0) = (picGeoAffine f).symm 0 := by
  apply (picGeoAffine f).injective
  rw [picGeoGlueMap_coord, Equiv.apply_symm_apply, mul_zero]
#print axioms picGeoGlueMap_comp
end
end Q484.HeightFull


