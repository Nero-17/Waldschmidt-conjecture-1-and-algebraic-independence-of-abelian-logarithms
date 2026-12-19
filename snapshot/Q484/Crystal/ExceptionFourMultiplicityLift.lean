import Mathlib

namespace Q484.Crystal
open Module

variable {E V ι C J T : Type} [Field E] [AddCommGroup V] [Module E V]
    [Fintype ι] [Nonempty C]

/-- Use a common parameter set for all types. Each right coordinate
receives a separate copy of its kernel basis, padded with zero elsewhere. -/
theorem exceptionFourMultiplicityLift (P : (ι → E) →ₗ[E] V)
    (v : C → J → V) (hv : ∀ a j, v a j ∈ LinearMap.range P)
    (slot : C × Fin (finrank E (LinearMap.ker P)) ↪ T) :
    ∃ (x : C → J → ι → E) (u : C → T → ι → E),
      (∀ a j, P (x a j) = v a j) ∧ (∀ a t, P (u a t) = 0) ∧
      LinearMap.ker P ≤ Submodule.span E (Set.range fun z : C × T => u z.1 z.2) := by
  classical
  have pre (a : C) (j : J) : ∃ y, P y = v a j := hv a j
  choose x hx using pre
  let b := Module.finBasis E (LinearMap.ker P)
  let w (a : C) (z : C × Fin (finrank E (LinearMap.ker P))) : LinearMap.ker P :=
    if a = z.1 then b z.2 else 0
  let U (a : C) := Function.extend slot (w a) (fun _ => 0)
  let u (a : C) (t : T) := (U a t).val
  refine ⟨x,u,hx,fun a t => (U a t).property,?_⟩
  intro y hy
  let a := Classical.arbitrary C
  let z : LinearMap.ker P := ⟨y,hy⟩
  have repr := congrArg (LinearMap.ker P).subtype (b.sum_repr z)
  rw [map_sum] at repr
  change _ = y at repr
  rw [← repr]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨(a,slot (a,i)),?_⟩
  change (Function.extend slot (w a) (fun _ => 0) (slot (a,i))).val = (b i).val
  rw [slot.injective.extend_apply]
  simp [w]

#print axioms exceptionFourMultiplicityLift
end Q484.Crystal
