import Q484.Crystal.TraceTangentChoice

namespace Q484.Crystal

section
variable {R : Type*} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (α : R) (t : ℤ) (traceEq : α + dual α = (t : R))

include fixInt norm traceEq in
theorem deuring72_degree (a b : ℤ) :
    deg ((a : R) * α + (b : R)) = a^2 * deg α + a*b*t + b^2 := by
  apply Int.cast_injective (α := R)
  have hdual : dual ((a : R) * α) = (a : R) * dual α := by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  rw [← norm, map_add, hdual, fixInt]
  push_cast
  rw [← norm α, ← traceEq]
  have ha := Int.cast_commute a α
  have hb := Int.cast_commute b α
  have hab := Int.cast_commute a (b : R)
  rw [add_mul, mul_add, mul_add, mul_assoc (a : R) α, ← mul_assoc α,
    ha.eq.symm, mul_assoc (a : R) α (b : R), hb.eq.symm,
    ← mul_assoc (b : R) (a : R) (dual α), hab.eq.symm]
  noncomm_ring

include fixInt norm traceEq in
theorem deuring72_shift {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (D : R →+* k) (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (irr : (2 : R) * α ≠ (t : R)) :
    ∃ m : ℤ, 0 < deg (α + (m : R)) ∧
      (∀ b : ℤ, b^2 ≠ deg (α + (m : R))) ∧
      D (dual (α + (m : R))) ≠ 0 ∧
      ((deg (α + (m : R)) : k) ≠ 0 ∨
       (p = 2 ∧ D (α + (m : R)) = 0 ∧ D (dual (α + (m : R))) = 1)) := by
  have formula := deuring72_degree dual fixInt deg norm α t traceEq
  have disc := norm_discriminant α t (deg α) deg pos formula irr
  have ht : D α + D (dual α) = (t : k) := by rw [← map_add, traceEq, map_intCast]
  have hn : D α * D (dual α) = (deg α : k) := by rw [← map_mul, norm, map_intCast]
  obtain ⟨m, hm, hs, hc⟩ := norm_choice p t (deg α) _ _ ht hn disc
  have eq : deg (α + (m : R)) = m^2 + t*m + deg α := by
    simpa only [Int.cast_one, one_mul, one_pow, mul_comm m t, add_comm, add_left_comm,
      add_assoc] using formula 1 m
  refine ⟨m, ?_⟩
  rw [eq, map_add dual, fixInt, map_add D, map_add D, map_intCast]
  refine ⟨hm, hs, ?_, hc⟩
  rcases hc with h | ⟨_, _, h⟩
  · intro e
    apply h
    push_cast
    rw [← ht, ← hn]
    linear_combination (D α + (m : k)) * e
  · rw [h]
    exact one_ne_zero

end
end Q484.Crystal
