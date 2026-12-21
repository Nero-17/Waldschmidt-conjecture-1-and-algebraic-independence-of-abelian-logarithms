import Q484.Unnumbered.AppASubIndexActualN6

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Module
local notation "Idx" => Fin 3 × Fin 3

theorem subActualNext {n N : ℕ} [NeZero N]
    (W : Submodule ℚ (Idx → ℚ)) (b : Basis (Fin n) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin n) ℤ T)
    (S : AddSubgroup (Idx → ZMod N))
    (hs : (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index = 1)
    (B : ℝ) (hB : 0 < B) (hb : ∀ i, ‖(t i).val.val‖ ≤ B)
    (r : ℝ) (hr : 3^9 < r) :
    ((S ⊔ T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index : ℝ)
      < r * B^n := by
  let f : lattice W →+ (Idx → ZMod N) :=
    (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
  have he : f.range = (lattice W).toAddSubgroup.map (reduceIntegral N) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y.val, y.property, hy⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨⟨y, hy⟩, hxy⟩
  have hi : (S ⊔ f.range).index = 1 := by rw [he, hs]
  exact lt_of_not_ge fun h => hr.not_ge
    ((appASubIndexActualN6 W b T t f S hi B hB hb).2.2 r h)

#print axioms subActualNext
end Q484.Tensor
