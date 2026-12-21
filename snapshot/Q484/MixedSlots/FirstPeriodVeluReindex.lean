import Mathlib

namespace Q484.MixedSlots

theorem firstPeriodVeluReindex {G D K : Type*} [AddCommGroup G] [AddCommGroup D]
    [AddCommMonoid K] {H : AddSubgroup G} [Fintype H] [Fintype (Multiplicative D)]
    (f : H ≃+ D) (P : G) (coord : G → K) :
    (∑ j : Multiplicative D, coord (P + (f.symm j.toAdd).val)) =
      ∑ h : H, coord (P + h.val) := by
  let e : Multiplicative D ≃ H :=
    { toFun := fun j => f.symm j.toAdd
      invFun := fun h => Multiplicative.ofAdd (f h)
      left_inv := fun j => by
        change Multiplicative.ofAdd (f (f.symm j.toAdd)) = j
        rw [f.apply_symm_apply]
        rfl
      right_inv := fun h => f.symm_apply_apply h }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

#print axioms firstPeriodVeluReindex
end Q484.MixedSlots
