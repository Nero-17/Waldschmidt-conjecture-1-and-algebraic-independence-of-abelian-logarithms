import Q484.SignedFull.KatoCycloActual27
import Q484.SignedFull.KatoCycloSign23

namespace Q484.Signed
open scoped TensorProduct
open TensorProduct

set_option maxHeartbeats 1000000

theorem katoExtend27 {p : ℕ} [Fact p.Prime] {D U Δ : Type}
    [AddCommGroup D] [AddCommGroup U] [Group Δ]
    [Module ℤ_[p] D] [Module ℤ_[p] U]
    (R : D →+ U) (C : U →+ D) (A : Δ → U →+ U)
    (one : ∀ b, A 1 b = b) (mul : ∀ x y b, A (x*y) b = A x (A y b))
    (r : ∀ (a : ℤ_[p]) b, R (a • b) = a • R b)
    (c : ∀ (a : ℤ_[p]) b, C (a • b) = a • C b)
    (act : ∀ x (a : ℤ_[p]) b, A x (a • b) = a • A x b) :
    ∃ (res : (ℚ_[p] ⊗[ℤ_[p]] D) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U))
      (cor : (ℚ_[p] ⊗[ℤ_[p]] U) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] D))
      (action : Δ →* ((ℚ_[p] ⊗[ℤ_[p]] U) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U))),
      (∀ b, res ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] R b) ∧
      (∀ b, cor ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] C b) ∧
      (∀ x b, action x ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] A x b) := by
  let R' : D →ₗ[ℤ_[p]] U := { R with map_smul' := r }
  let C' : U →ₗ[ℤ_[p]] D := { C with map_smul' := c }
  let A' (x : Δ) : U →ₗ[ℤ_[p]] U := { A x with map_smul' := act x }
  let B (x : Δ) := (A' x).baseChange ℚ_[p]
  have unit : ∀ z, B 1 z = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a b => change a ⊗ₜ[ℤ_[p]] A 1 b = _; rw [one]
    | add a b ha hb => rw [map_add, ha, hb]
  have prod : ∀ x y z, B (x*y) z = B x (B y z) := by
    intro x y z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change a ⊗ₜ[ℤ_[p]] A (x*y) b = a ⊗ₜ[ℤ_[p]] A x (A y b)
      rw [mul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  let E (x : Δ) : (ℚ_[p] ⊗[ℤ_[p]] U) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U) :=
    { B x with
      invFun := B x⁻¹
      left_inv := fun z => by
        change B x⁻¹ (B x z) = z
        rw [← prod, inv_mul_cancel, unit]
      right_inv := fun z => by
        change B x (B x⁻¹ z) = z
        rw [← prod, mul_inv_cancel, unit] }
  let F : Δ →* ((ℚ_[p] ⊗[ℤ_[p]] U) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U)) :=
    { toFun := E
      map_one' := LinearEquiv.ext unit
      map_mul' := fun x y => LinearEquiv.ext (prod x y) }
  exact ⟨R'.baseChange ℚ_[p], C'.baseChange ℚ_[p], F, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩

#print axioms katoExtend27
end Q484.Signed
