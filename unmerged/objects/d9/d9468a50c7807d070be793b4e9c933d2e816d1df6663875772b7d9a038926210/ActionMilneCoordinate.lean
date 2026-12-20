import Mathlib

namespace Q484.HeightFull

theorem actionMilneCoordinate {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (dim : ∀ i, Module.finrank ℂ (M i) = 1) (o : ι) (v : M o) (hv : v ≠ 0) :
    ∃ f : ∀ i, M i ≃ₗ[ℂ] ℂ, f o v = 1 := by
  letI : ∀ i, FiniteDimensional ℂ (M i) :=
    fun i => FiniteDimensional.of_finrank_pos (by rw [dim]; decide)
  let g : ∀ i, M i ≃ₗ[ℂ] ℂ :=
    fun i => LinearEquiv.ofFinrankEq (M i) ℂ ((dim i).trans (CommSemiring.finrank_self ℂ).symm)
  have h : g o v ≠ 0 := (map_ne_zero_iff (g o) (g o).injective).mpr hv
  let scale : ℂ ≃ₗ[ℂ] ℂ :=
    { toFun := fun z => z / g o v
      invFun := fun z => z * g o v
      left_inv := fun z => div_mul_cancel₀ z h
      right_inv := fun z => mul_div_cancel_right₀ z h
      map_add' := fun x y => add_div x y _
      map_smul' := by intro x y; exact mul_div_assoc x y _ }
  exact ⟨fun i => (g i).trans scale, div_self h⟩

#print axioms actionMilneCoordinate
end Q484.HeightFull
