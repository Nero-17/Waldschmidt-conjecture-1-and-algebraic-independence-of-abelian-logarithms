import Mathlib.LinearAlgebra.Basis.Basic

namespace Q484.Crystal

theorem localCompare23 {K W H C T : Type*} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup C] [Module K C] [AddCommGroup T] [Module K T]
    (cm : H ≃ₗ[K] C) (yc : W ≃ₗ[K] H) (cmp : W ≃ₗ[K] C)
    (h : ∀ z, cm (yc z) = cmp z) (y : H ≃ₗ[K] T) (L : W →ₗ[K] T)
    (hy : ∀ z, y (yc z) = L z) : ∀ z, y (cm.symm z) = L (cmp.symm z) := by
  intro z
  have e : cm.symm z = yc (cmp.symm z) := by
    apply cm.injective
    rw [cm.apply_symm_apply, h, cmp.apply_symm_apply]
  rw [e, hy]

#print axioms localCompare23
end Q484.Crystal
