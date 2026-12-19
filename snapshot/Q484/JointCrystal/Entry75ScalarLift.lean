import Mathlib

namespace Q484.JointCrystal

theorem entry75ScalarLift {C : Type*} [AddCommGroup C]
    (exp : ℂ →+ C) (fc : AddMonoid.End C)
    (multiplier : ∃ t : ℂ, ∀ z, exp (t * z) = fc (exp z)) :
    ∃ h : ℂ → ℂ, h 0 = 0 ∧ (∀ z, exp (h z) = fc (exp z)) ∧
      Continuous h ∧ DifferentiableAt ℂ h 0 := by
  obtain ⟨t, ht⟩ := multiplier
  exact ⟨fun z => t * z, mul_zero t, ht, continuous_const.mul continuous_id,
    ((hasDerivAt_id' (0 : ℂ)).const_mul t).differentiableAt⟩

#print axioms entry75ScalarLift
end Q484.JointCrystal
