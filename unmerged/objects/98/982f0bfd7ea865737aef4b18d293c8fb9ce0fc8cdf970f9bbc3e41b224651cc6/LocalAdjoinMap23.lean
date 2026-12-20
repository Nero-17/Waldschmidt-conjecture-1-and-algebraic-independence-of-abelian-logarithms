import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Q484.Crystal

theorem localAdjoinMap23 {F L K : Type*} [Field F] [Field L] [Field K] [Algebra F L]
    (a : L) (ha : IntermediateField.adjoin F ({a} : Set L) = ⊤)
    (σ τ : L →+* K) (hF : ∀ x : F, σ (algebraMap F L x) = τ (algebraMap F L x))
    (h : σ a = τ a) : σ = τ := by
  let S : IntermediateField F L := {
    carrier := {x | σ x = τ x}
    zero_mem' := by change σ 0 = τ 0; rw [map_zero, map_zero]
    one_mem' := by change σ 1 = τ 1; rw [map_one, map_one]
    add_mem' := by
      intro x y hx hy
      change σ x = τ x at hx
      change σ y = τ y at hy
      change σ (x + y) = τ (x + y)
      rw [map_add, map_add, hx, hy]
    mul_mem' := by
      intro x y hx hy
      change σ x = τ x at hx
      change σ y = τ y at hy
      change σ (x * y) = τ (x * y)
      rw [map_mul, map_mul, hx, hy]
    algebraMap_mem' := hF
    inv_mem' := by
      intro x hx
      change σ x = τ x at hx
      change σ x⁻¹ = τ x⁻¹
      rw [map_inv₀, map_inv₀, hx] }
  have hs : IntermediateField.adjoin F ({a} : Set L) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h)
  rw [ha] at hs
  apply RingHom.ext
  intro x
  exact hs (show x ∈ (⊤ : IntermediateField F L) from trivial)

#print axioms localAdjoinMap23
end Q484.Crystal
