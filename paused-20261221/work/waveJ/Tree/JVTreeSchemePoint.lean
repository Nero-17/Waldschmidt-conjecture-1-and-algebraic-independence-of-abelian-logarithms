import Q484.Geometry.Isogeny

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem pointsOver_nsmul_zero_iff_comp (B : AbelianVariety K)
    (n : ℕ) (x : B.pointsOver L) :
    n • x = 0 ↔
      x.toMul.left ≫ (B.multiplication n).left = (0 : B.pointsOver L).toMul.left := by
  have e : x.toMul ≫ B.multiplication n = (n • x).toMul := by
    rw [B.multiplication_apply, natCast_zsmul]
  constructor
  · intro h
    rw [h] at e
    exact congrArg (fun f => f.left) e
  · intro h
    apply Additive.toMul.injective
    rw [← e]
    apply Over.OverMorphism.ext
    exact h

noncomputable def pointsOver_kernel_equiv_comp (B : AbelianVariety K) (L : Type)
    [Field L] [Algebra K L] (n : ℕ) :
    {x : B.pointsOver L // n • x = 0} ≃
    {x : B.pointsOver L // x.toMul.left ≫ (B.multiplication n).left =
      (0 : B.pointsOver L).toMul.left} where
  toFun x := ⟨x.val, (B.pointsOver_nsmul_zero_iff_comp n x.val).mp x.property⟩
  invFun x := ⟨x.val, (B.pointsOver_nsmul_zero_iff_comp n x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def pointsOver_two_kernel_equiv_scheme (B : AbelianVariety K) (L : Type)
    [Field L] [Algebra K L] :
    {x : B.pointsOver L // (2 : ℕ) • x = 0} ≃
    {q : _ ⟶ B.variety.left // q ≫ B.variety.hom = fieldSpecMap K L ∧
      q ≫ (B.multiplication 2).left = (0 : B.pointsOver L).toMul.left} where
  toFun x := ⟨x.val.toMul.left, Over.w x.val.toMul,
    (B.pointsOver_nsmul_zero_iff_comp 2 x.val).mp x.property⟩
  invFun q := by
    let x : B.pointsOver L := Additive.ofMul (Over.homMk q.val q.property.1)
    exact ⟨x, (B.pointsOver_nsmul_zero_iff_comp 2 x).mpr q.property.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    rfl
  right_inv q := Subtype.ext rfl

end Q484.Geometry.AbelianVariety
