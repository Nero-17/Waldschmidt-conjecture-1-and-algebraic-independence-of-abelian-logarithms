import Q484.HeightFull.PicGeoIso
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
variable {S D : Scheme}
noncomputable def picGeoAffine (f : D ⟶ S) :
    PicGeoPt (𝔸(Unit; S) ↘ S) f ≃ Γ(D, ⊤) where
  toFun g := g.val.appTop (coord S ())
  invFun r := ⟨homOfVector f (fun _ : Unit => r), by rw [homOfVector_over]⟩
  left_inv g := by
    apply Subtype.ext
    apply AlgebraicGeometry.AffineSpace.hom_ext
    · exact (homOfVector_over _ _).trans g.property.symm
    · intro i
      cases i
      rw [homOfVector_appTop_coord]
  right_inv r := by simp
end Q484.HeightFull
