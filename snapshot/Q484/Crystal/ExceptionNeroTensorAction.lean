import Mathlib

open scoped TensorProduct

namespace Q484.Crystal.NeroFirstCopy

theorem tensorAction {S H : Type} [AddCommGroup S] [AddCommGroup H] [Module ℚ H]
    (a : S →+ H) : ∃ f : (S ⊗[ℤ] ℚ) →+ H, ∀ s : S, f (s ⊗ₜ[ℤ] (1 : ℚ)) = a s := by
  let b : S →+ (ℚ →ₗ[ℤ] H) :=
    { toFun := fun s => (LinearMap.toSpanSingleton ℚ H (a s)).restrictScalars ℤ
      map_zero' := by
        ext q
        change q • a 0 = 0
        rw [map_zero, smul_zero]
      map_add' := by
        intro s t
        ext q
        change q • a (s + t) = q • a s + q • a t
        rw [map_add, smul_add] }
  refine ⟨(TensorProduct.lift b.toIntLinearMap).toAddMonoidHom, fun s => ?_⟩
  change (1 : ℚ) • a s = a s
  exact one_smul ℚ (a s)

#print axioms tensorAction

end Q484.Crystal.NeroFirstCopy
