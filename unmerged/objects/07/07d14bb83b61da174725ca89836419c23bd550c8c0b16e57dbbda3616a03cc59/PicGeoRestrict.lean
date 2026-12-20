import Q484.HeightFull.PicGeoIso
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {S X T D D' : Scheme} (p : X ⟶ S) (i : T ⟶ S) (f : D ⟶ T)

noncomputable def picGeoRestrict :
    PicGeoPt p (f ≫ i) ≃ PicGeoPt (pullback.snd p i) f where
  toFun g := ⟨pullback.lift g.val f g.property, pullback.lift_snd _ _ _⟩
  invFun g := ⟨g.val ≫ pullback.fst p i, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, g.property]⟩
  left_inv g := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv g := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans g.property.symm

theorem picGeoRestrict_fst (g : PicGeoPt p (f ≫ i)) :
    (picGeoRestrict p i f g).val ≫ pullback.fst p i = g.val :=
  pullback.lift_fst _ _ _

def picGeoRestrictPre (k : D' ⟶ D) (g : PicGeoPt p (f ≫ i)) :
    PicGeoPt p ((k ≫ f) ≫ i) :=
  ⟨k ≫ g.val, by rw [Category.assoc, g.property, Category.assoc]⟩

theorem picGeoRestrict_natural (k : D' ⟶ D) (g : PicGeoPt p (f ≫ i)) :
    picGeoRestrict p i (k ≫ f) (picGeoRestrictPre p i f k g) =
      picGeoPre k (picGeoRestrict p i f g) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [picGeoRestrict_fst]
    change k ≫ g.val = (k ≫ (picGeoRestrict p i f g).val) ≫ pullback.fst p i
    rw [Category.assoc, picGeoRestrict_fst]
  · exact (picGeoRestrict p i (k ≫ f) (picGeoRestrictPre p i f k g)).property.trans (picGeoPre k (picGeoRestrict p i f g)).property.symm
#print axioms picGeoRestrict
#print axioms picGeoRestrict_natural
end Q484.HeightFull
