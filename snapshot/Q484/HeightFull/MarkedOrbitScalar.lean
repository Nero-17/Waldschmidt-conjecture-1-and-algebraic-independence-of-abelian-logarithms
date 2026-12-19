import Q484.HeightFull.ActionKernel

namespace Q484.HeightFull
variable {F V : Type} [Field F] [AddCommGroup V]

theorem markedOrbitScalar (axis : Additive Fˣ →+ V) (inj : Function.Injective axis)
    (base : V) (s : F) :
    ∃ coord : V → F, (∀ x (t : Fˣ), coord (x + axis (Additive.ofMul t)) = coord x * (t : F)) ∧
      ∀ t : Fˣ, coord (base + axis (Additive.ofMul t)) = s * (t : F) := by
  classical
  let fibre (x : V) := ∃ t : Additive Fˣ, base + axis t = x
  let coord (x : V) := if h : fibre x then s * (h.choose.toMul : F) else 0
  have onAxis (t : Additive Fˣ) : coord (base + axis t) = s * (t.toMul : F) := by
    have h : fibre (base + axis t) := ⟨t,rfl⟩
    have eq : h.choose = t := inj (add_left_cancel h.choose_spec)
    simp only [coord, dif_pos h, eq]
  refine ⟨coord,?_,fun t => onAxis (Additive.ofMul t)⟩
  intro x t
  by_cases h : fibre x
  · obtain ⟨a,rfl⟩ := h
    rw [add_assoc, ← map_add, onAxis, onAxis, mul_assoc]
    rfl
  · have h' : ¬ fibre (x + axis (Additive.ofMul t)) := by
      rintro ⟨a,ha⟩
      apply h
      refine ⟨a - Additive.ofMul t,?_⟩
      rw [map_sub,← add_sub_assoc,ha,add_sub_cancel_right]
    simp only [coord, dif_neg h, dif_neg h', zero_mul]

#print axioms markedOrbitScalar
end Q484.HeightFull
