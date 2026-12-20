import JTorJoin
namespace Q484.Local
variable {H G : Type*} [Group H] [Group G]
noncomputable def fwKernelSplit (f : H →* G) (hf : Function.Surjective f) : H ≃ G × f.ker where
  toFun x := (f x, ⟨(hf (f x)).choose⁻¹ * x, by
    change f ((hf (f x)).choose⁻¹ * x) = 1
    rw [map_mul, map_inv, (hf (f x)).choose_spec, inv_mul_cancel]⟩)
  invFun p := (hf p.1).choose * p.2.val
  left_inv x := mul_inv_cancel_left _ _
  right_inv := by
    rintro ⟨y, z⟩
    have hz : f z.val = 1 := z.property
    have h : f ((hf y).choose * z.val) = y := by
      rw [map_mul, (hf y).choose_spec, hz, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (hf (f ((hf y).choose * z.val))).choose⁻¹ * ((hf y).choose * z.val) = z.val
    rw [h, inv_mul_cancel_left]
@[simp] theorem fwKernelSplit_fst (f : H →* G) (hf : Function.Surjective f) (x : H) :
    (fwKernelSplit f hf x).1 = f x := rfl
end Q484.Local
