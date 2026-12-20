import Q484.HeightFull.ActionMilneCoordinate

namespace Q484.HeightFull

theorem actionPolarMul {E : Type*} [Zero E]
    (M : E → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (dim : ∀ a, Module.finrank ℂ (M a) = 1) (one : M 0) (hne : one ≠ 0) :
    ∃ mul : ∀ a, M a →ₗ[ℂ] M 0 →ₗ[ℂ] M a,
      ∀ a (v : M a) (l : ℂ), mul a v (l • one) = l • v := by
  obtain ⟨f, h⟩ := actionMilneCoordinate M dim 0 one hne
  refine ⟨fun a => (LinearMap.smulRight (f 0).toLinearMap
    (LinearMap.id : M a →ₗ[ℂ] M a)).flip, ?_⟩
  intro a v l
  change f 0 (l • one) • v = l • v
  rw [map_smul, h, smul_eq_mul, mul_one]

#print axioms actionPolarMul
end Q484.HeightFull
