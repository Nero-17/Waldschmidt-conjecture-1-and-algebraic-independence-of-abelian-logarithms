import Mathlib
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actionRankGenericHom {T : Scheme.{0}} {G B X Y : Over T}
    [GrpObj G] [GrpObj B] [GrpObj X] [GrpObj Y]
    (e : G ≅ X) (d : B ≅ Y) [IsMonHom e.hom] [IsMonHom d.hom]
    {f : G ⟶ B} {g : X ⟶ Y} [IsMonHom f]
    (h : f ≫ d.hom = e.hom ≫ g) : IsMonHom g := by
  haveI : IsMonHom e.inv := by
    constructor
    · rw [MonObj.one_eq_one,MonObj.one_eq_one]
      apply (cancel_mono e.hom).mp
      rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,MonObj.one_comp]
    · rw [MonObj.mul_eq_mul,MonObj.mul_eq_mul,MonObj.comp_mul]
      apply (cancel_mono e.hom).mp
      rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,MonObj.mul_comp]
      simp
  rw [show g = e.inv ≫ f ≫ d.hom by rw [h,Iso.inv_hom_id_assoc]]
  infer_instance

#print axioms actionRankGenericHom
end Q484.HeightFull
