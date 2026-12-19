import Mathlib

open MulOpposite
namespace Q484.Crystal

/-- Right multiplication on the original algebra supplies a right inverse in the opposite. -/
theorem exceptionNeroOppInjective {D K H : Type*}
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] [NoZeroDivisors D]
    [Field K] [AddCommGroup H] [Module K H] [Nontrivial H]
    (p : Dᵐᵒᵖ →+* Module.End K H) : Function.Injective p := by
  intro x y h
  by_contra hne
  have hd : (x - y).unop ≠ 0 := by
    intro hz
    apply sub_ne_zero.mpr hne
    apply unop_injective
    rw [hz, unop_zero]
  let f : D →ₗ[ℚ] D :=
    { toFun := fun z => z * (x - y).unop
      map_add' := fun a b => add_mul a b _
      map_smul' := fun c a => smul_mul_assoc c a _ }
  have hinj : Function.Injective f := by
    intro a b hab
    have he : (a - b) * (x - y).unop = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  obtain ⟨z, hz⟩ := hsurj 1
  have ho : (x - y) * op z = 1 := by
    apply unop_injective
    change z * (x - y).unop = (1 : Dᵐᵒᵖ).unop
    simpa only [unop_one] using (show z * (x - y).unop = 1 from hz)
  have hc := congrArg p ho
  rw [map_mul, map_sub, h, sub_self, zero_mul, map_one] at hc
  exact zero_ne_one hc

#print axioms exceptionNeroOppInjective
end Q484.Crystal
