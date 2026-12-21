import Q484.Geometry.Isogeny

open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K L Y : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup Y] (B : AbelianVariety K) (e : B.pointsOver L ≃+ Y)

noncomputable def tree_two_kernel_transport :
    {x : B.pointsOver L // (2 : ℕ) • x = 0} ≃
      {y : Y // (2 : ℕ) • y = 0} where
  toFun x := ⟨e x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by rw [← map_nsmul, y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

theorem tree_two_kernel_transport_nonzero
    (x : {x : B.pointsOver L // (2 : ℕ) • x = 0}) :
    (B.tree_two_kernel_transport e x).val ≠ 0 ↔ x.val ≠ 0 := by
  change e x.val ≠ 0 ↔ x.val ≠ 0
  constructor
  · exact fun h hx => h ((congrArg e hx).trans (map_zero e))
  · exact fun h hx => h (e.injective (hx.trans (map_zero e).symm))

theorem tree_two_kernel_witness
    (x : B.pointsOver L) (hx : x ≠ 0) (ht : (2 : ℕ) • x = 0) :
    e x ≠ 0 ∧ (2 : ℕ) • e x = 0 := by
  exact ⟨(B.tree_two_kernel_transport_nonzero e ⟨x, ht⟩).mpr hx,
    (B.tree_two_kernel_transport e ⟨x, ht⟩).property⟩

theorem tree_two_kernel_witness_inverse
    (y : Y) (hy : y ≠ 0) (ht : (2 : ℕ) • y = 0) :
    e.symm y ≠ 0 ∧ (2 : ℕ) • e.symm y = 0 := by
  refine ⟨fun h => hy ?_, ((B.tree_two_kernel_transport e).symm ⟨y, ht⟩).property⟩
  exact (e.apply_symm_apply y).symm.trans ((congrArg e h).trans (map_zero e))

include e in
theorem tree_two_kernel_exists_iff :
    (∃ x : B.pointsOver L, x ≠ 0 ∧ (2 : ℕ) • x = 0) ↔
      ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  constructor
  · rintro ⟨x, hx, ht⟩
    exact ⟨e x, B.tree_two_kernel_witness e x hx ht⟩
  · rintro ⟨y, hy, ht⟩
    exact ⟨e.symm y, B.tree_two_kernel_witness_inverse e y hy ht⟩

end Q484.Geometry.AbelianVariety
