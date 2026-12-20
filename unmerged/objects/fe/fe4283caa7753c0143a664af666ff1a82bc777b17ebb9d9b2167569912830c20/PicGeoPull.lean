import Q484.HeightFull.PicGeoBase
import Q484.HeightFull.PicGeoFamily
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry TensorProduct
variable {S W : Scheme}
noncomputable def picGeoPullLine (i : S ⟶ W) (f : Γ(W, ⊤))
    (reg : ∀ x y, x * f = y * f → x = y) : PicGeoLine S where
  M {D} g := by
    letI := (g ≫ i).appTop.hom.toAlgebra
    exact Γ(D, ⊤) ⊗[Γ(W, ⊤)] (Ideal.span ({f} : Set Γ(W, ⊤)))
  add {D} g := by
    letI := (g ≫ i).appTop.hom.toAlgebra
    exact inferInstanceAs (AddCommGroup (Γ(D, ⊤) ⊗[Γ(W, ⊤)] (Ideal.span ({f} : Set Γ(W, ⊤)))))
  modu {D} g := by
    letI := (g ≫ i).appTop.hom.toAlgebra
    exact inferInstanceAs (Module Γ(D, ⊤) (Γ(D, ⊤) ⊗[Γ(W, ⊤)] (Ideal.span ({f} : Set Γ(W, ⊤)))))
  b {D} g := by
    letI := (g ≫ i).appTop.hom.toAlgebra
    exact picGeoBase Γ(D, ⊤) f reg

noncomputable def picGeoTranslated (t : S ⟶ S) (U Z : S.Opens) (h : U ≤ t ⁻¹ᵁ Z) :
    U.toScheme ⟶ Z.toScheme :=
  IsOpenImmersion.lift Z.ι (U.ι ≫ t) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,h a.property⟩,rfl⟩)

theorem picGeoTranslated_fac (t : S ⟶ S) (U Z : S.Opens) (h : U ≤ t ⁻¹ᵁ Z) :
    picGeoTranslated t U Z h ≫ Z.ι = U.ι ≫ t :=
  IsOpenImmersion.lift_fac _ _ _
#print axioms picGeoPullLine
#print axioms picGeoTranslated_fac
end Q484.HeightFull
