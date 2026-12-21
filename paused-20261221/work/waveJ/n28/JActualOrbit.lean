import J26Lift
namespace Q484.CrystalFull
theorem quadratic_of_same_lift
    {E D Y : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup Y]
    (r : E →+ D) (f : D ≃+ Y)
    (a : AddMonoid.End E) (β : AddMonoid.End Y)
    (t q : ℤ) (hr : Function.Surjective r)
    (comm : ∀ x, f (r (a x)) = β (f (r x)))
    (hpoly : ∀ x, a (a x) - t • a x + q • x ∈ r.ker)
    (y : Y) : β (β y) - t • β y + q • y = 0 := by
  obtain ⟨x, hx⟩ := hr (f.symm y)
  have hy : f (r x) = y := by rw [hx, f.apply_symm_apply]
  have h : r (a (a x) - t • a x + q • x) = 0 := hpoly x
  have hf := congrArg f h
  simp only [map_add, map_sub, map_zsmul, comm, hy, map_zero] at hf
  exact hf
end Q484.CrystalFull
