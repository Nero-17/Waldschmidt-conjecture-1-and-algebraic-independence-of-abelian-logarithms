import Q484.HeightFull.ActionPolarHomFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
open scoped Classical
set_option maxHeartbeats 1000000

variable {S : Scheme} {X Y : Scheme}

def PicGeoPt (p : X ⟶ S) {D : Scheme} (f : D ⟶ S) :=
  {g : D ⟶ X // g ≫ p = f}

def picGeoPre {p : X ⟶ S} {D D' : Scheme} {f : D ⟶ S}
    (k : D' ⟶ D) (g : PicGeoPt p f) : PicGeoPt p (k ≫ f) :=
  ⟨k ≫ g.val, by rw [Category.assoc, g.property]⟩

structure PicGeoNat (p : X ⟶ S) (q : Y ⟶ S) where
  ev : ∀ {D : Scheme} (f : D ⟶ S), PicGeoPt p f ≃ PicGeoPt q f
  natural : ∀ {D D' : Scheme} {f : D ⟶ S} (k : D' ⟶ D) (g : PicGeoPt p f),
    (ev (k ≫ f) (picGeoPre k g)).val = k ≫ (ev f g).val

theorem picGeoIso {p : X ⟶ S} {q : Y ⟶ S} (N : PicGeoNat p q) :
    ∃ t : X ≅ Y, t.hom ≫ q = p ∧
      ∀ {D : Scheme} {f : D ⟶ S} (g : PicGeoPt p f), g.val ≫ t.hom = (N.ev f g).val := by
  let a := N.ev p ⟨𝟙 X, Category.id_comp p⟩
  let b := (N.ev q).symm ⟨𝟙 Y, Category.id_comp q⟩
  have he : ∀ {D : Scheme} {f : D ⟶ S} (g : PicGeoPt p f), g.val ≫ a.val = (N.ev f g).val := by
    rintro D _ ⟨g,rfl⟩
    simpa [a,picGeoPre] using (N.natural g ⟨𝟙 X,Category.id_comp p⟩).symm
  have hba : b.val ≫ a.val = 𝟙 Y := by
    rw [he b]
    exact congrArg Subtype.val ((N.ev q).apply_symm_apply ⟨𝟙 Y, Category.id_comp q⟩)
  have hab : a.val ≫ b.val = 𝟙 X := by
    have h : (⟨a.val ≫ b.val, by rw [Category.assoc,b.property,a.property]⟩ : PicGeoPt p p) =
        ⟨𝟙 X, Category.id_comp p⟩ := by
      apply (N.ev p).injective
      apply Subtype.ext
      exact (he (f:=p) ⟨a.val ≫ b.val, by rw [Category.assoc,b.property,a.property]⟩).symm.trans (by
        change (a.val ≫ b.val) ≫ a.val = a.val
        rw [Category.assoc,hba,Category.comp_id])
    exact congrArg Subtype.val h
  exact ⟨⟨a.val,b.val,hab,hba⟩, a.property, he⟩

#print axioms picGeoIso
end Q484.HeightFull


