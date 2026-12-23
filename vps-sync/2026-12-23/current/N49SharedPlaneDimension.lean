import Mathlib

namespace Q484.Curve
open Module

theorem n49SharedPlaneDimension {L E J : Type*} [Field L] [AddCommGroup E] [Module L E]
    [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (a r : J → ℕ)
    (e : E ≃ₗ[L] (∀ j, B j → Fin (a j) → L))
    (S : ∀ j, Submodule L (Fin (a j) → L)) (dim : ∀ j, finrank L (S j) = r j) :
    ∃ W : Submodule L E, (∀ x, x ∈ W ↔ ∀ j b, e x j b ∈ S j) ∧
      finrank L W = ∑ j, Fintype.card (B j) * r j := by
  classical
  let W : Submodule L E :=
    { carrier := {x | ∀ j b, e x j b ∈ S j}
      zero_mem' := by intro j b; simp
      add_mem' := by
        intro x y hx hy j b
        rw [map_add]
        exact (S j).add_mem (hx j b) (hy j b)
      smul_mem' := by
        intro c x hx j b
        rw [map_smul]
        exact (S j).smul_mem c (hx j b) }
  let u : W ≃ₗ[L] (∀ j, B j → ↥(S j)) :=
    { toFun := fun x j b => ⟨e x.val j b,x.property j b⟩
      invFun := fun y => ⟨e.symm (fun j b => (y j b).val), by
        change ∀ j b, e (e.symm (fun j b => (y j b).val)) j b ∈ S j
        rw [e.apply_symm_apply]
        exact fun j b => (y j b).property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact e.symm_apply_apply x.val
      right_inv := by
        intro y
        funext j b
        apply Subtype.ext
        exact congrArg (fun z : ∀ j, B j → Fin (a j) → L => z j b)
          (e.apply_symm_apply (fun j b => (y j b).val))
      map_add' := by
        intro x y
        funext j b
        apply Subtype.ext
        exact congrArg (fun z : ∀ j, B j → Fin (a j) → L => z j b) (e.map_add x.val y.val)
      map_smul' := by
        intro c x
        funext j b
        apply Subtype.ext
        exact congrArg (fun z : ∀ j, B j → Fin (a j) → L => z j b) (e.map_smul c x.val) }
  refine ⟨W,fun _ => Iff.rfl,?_⟩
  rw [u.finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.finrank_pi_fintype]
  simp [dim]

#print axioms n49SharedPlaneDimension
end Q484.Curve
