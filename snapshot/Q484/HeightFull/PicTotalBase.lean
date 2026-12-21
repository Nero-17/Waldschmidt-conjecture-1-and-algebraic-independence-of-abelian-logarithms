import Q484.HeightFull.PicTotalTranslations
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {S T U : Scheme.{0}} {B : Over S} [GrpObj B]

def picTriBase (B : Over S) [GrpObj B] : PicTri B.left :=
  fun T x y z => ∃ (q : T ⟶ S) (a b : Over.mk q ⟶ B),
    a.left = x ∧ b.left = y ∧ (a * b).left = z

theorem picTriBaseNat : PicTriNat (picTriBase B) := by
  intro X Y f x y z h
  obtain ⟨q,a,b,rfl,rfl,rfl⟩ := h
  let g : Over.mk (f ≫ q) ⟶ Over.mk q := Over.homMk f rfl
  refine ⟨f ≫ q,g ≫ a,g ≫ b,rfl,rfl,?_⟩
  rw [← MonObj.comp_mul]
  rfl

theorem picTriBaseMul {X : Over S} (f : T ⟶ X.left)
    (x y : X ⟶ B) {z : T ⟶ B.left}
    (h : picTriBase B T (f ≫ x.left) (f ≫ y.left) z) :
    z = f ≫ (x*y).left := by
  obtain ⟨q,a,b,ha,hb,hz⟩ := h
  have he : q = f ≫ X.hom := by
    calc
      q = a.left ≫ B.hom := (Over.w a).symm
      _ = f ≫ X.hom := by rw [ha,Category.assoc,Over.w]
  subst q
  let g : Over.mk (f ≫ X.hom) ⟶ X := Over.homMk f rfl
  have ax : a = g ≫ x := Over.OverMorphism.ext ha
  have by' : b = g ≫ y := Over.OverMorphism.ext hb
  rw [← hz,ax,by',← MonObj.comp_mul]
  rfl

theorem picTriBaseDiv {X : Over S} (f : T ⟶ X.left)
    (x z : X ⟶ B) {y : T ⟶ B.left}
    (h : picTriBase B T (f ≫ x.left) y (f ≫ z.left)) :
    y = f ≫ (x⁻¹*z).left := by
  obtain ⟨q,a,b,ha,hb,hz⟩ := h
  have he : q = f ≫ X.hom := by
    calc
      q = a.left ≫ B.hom := (Over.w a).symm
      _ = f ≫ X.hom := by rw [ha,Category.assoc,Over.w]
  subst q
  let g : Over.mk (f ≫ X.hom) ⟶ X := Over.homMk f rfl
  have ax : a = g ≫ x := Over.OverMorphism.ext ha
  have cz : a * b = g ≫ z := Over.OverMorphism.ext hz
  have hb' : b = g ≫ (x⁻¹*z) := by
    apply mul_left_cancel (a := a)
    rw [cz,ax,← MonObj.comp_mul,mul_inv_cancel_left]
  rw [← hb,hb']
  rfl

#print axioms picTriBaseNat
#print axioms picTriBaseMul
#print axioms picTriBaseDiv
end Q484.HeightFull
