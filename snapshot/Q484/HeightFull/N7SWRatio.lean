import Q484.HeightFull.N7BasisPRCoordinates

namespace Q484.HeightFull

/-- The pairing scalar cancels before any transcendence argument.
The signed second coordinate is the negative of the ordinary one. -/
theorem n7SWRatio {L : Type*} [Field L] [CharZero L]
    {d m : L} {n : ℕ} {r : Bool → L} {x y : L}
    (hd : d ≠ 0) (hm : m ≠ 0) (hr : r true ≠ 0)
    (coords : x = ((-2/d)^n / m^2) * r false ∧
      y = ((-2/d)^n / m^2) * r true)
    (ht : Transcendental ℚ (r false / r true)) :
    y ≠ 0 ∧ x / y = r false / r true ∧ Transcendental ℚ (x / y) ∧
    (∀ z : L, x - z * y = 0 ↔ z = r false / r true) ∧
    (∀ z : L, x + z * (-y) = 0 ↔ z = r false / r true) := by
  have hc : (-2/d)^n / m^2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) hd)) (pow_ne_zero _ hm)
  have hy : y ≠ 0 := coords.2.symm ▸ mul_ne_zero hc hr
  have ratio : x / y = r false / r true := by
    rw [coords.1, coords.2, mul_div_mul_left _ _ hc]
  have root (z : L) : x - z * y = 0 ↔ z = r false / r true := by
    rw [← ratio, eq_div_iff hy, sub_eq_zero, eq_comm]
  refine ⟨hy, ratio, ratio.symm ▸ ht, root, ?_⟩
  intro z
  rw [mul_neg, ← sub_eq_add_neg, root]

#print axioms n7SWRatio
end Q484.HeightFull
