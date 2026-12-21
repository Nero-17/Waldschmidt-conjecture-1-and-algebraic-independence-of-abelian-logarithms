import Q484.Refs25.TorsionProduct

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- A chosen division point identifies the entire fibre with the torsion
kernel; the inverse translates by that same point. -/
noncomputable def fwDivisionLabel {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    (y b : Over.mk s ⟶ A.variety) (hb : b ^ N = y) :
    {x : Over.mk s ⟶ A.variety // x ^ N = y} ≃
      {t : Over.mk s ⟶ A.variety // t ^ N = 1} where
  toFun x := ⟨x.val * b⁻¹, by rw [mul_pow, inv_pow, x.property, hb, mul_inv_cancel]⟩
  invFun t := ⟨t.val * b, by rw [mul_pow, t.property, one_mul, hb]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv t := Subtype.ext (by simp)

theorem fwDivisionLabel_mark {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    (y b : Over.mk s ⟶ A.variety) (hb : b ^ N = y) :
    (fwDivisionLabel A s N y b hb ⟨b, hb⟩).val = 1 := by
  exact mul_inv_cancel b

end Q484.Local
