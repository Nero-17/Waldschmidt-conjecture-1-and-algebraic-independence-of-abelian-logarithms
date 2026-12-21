import Q484.CrystalFull.Deuring72Trace

namespace Q484.Crystal

theorem deuring72_nonscalar {R : Type*} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (α : R) (t : ℤ) (traceEq : α + dual α = (t : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (nonscalar : ∀ m : ℤ, α ≠ (m : R)) : (2 : R) * α ≠ (t : R) := by
  intro he
  have hz : deg 0 = 0 := by
    apply Int.cast_injective (α := R)
    rw [← norm, zero_mul, Int.cast_zero]
  have formula := deuring72_degree dual fixInt deg norm α t traceEq
  have e := formula 2 (-t)
  rw [Int.cast_ofNat, Int.cast_neg, he, add_neg_cancel, hz] at e
  have sq : t^2 = 4 * deg α := by nlinarith
  have even : ∃ m : ℤ, t = 2*m := by
    refine ⟨t / 2, ?_⟩
    by_contra h
    have odd : t = 2*(t/2)+1 := by omega
    have absurdEq : 4*deg α = 4*((t/2)^2 + t/2) + 1 := by
      rw [← sq]
      calc
        t^2 = (2*(t/2)+1)^2 := congrArg (fun u : ℤ => u^2) odd
        _ = _ := by ring
    omega
  obtain ⟨m, rfl⟩ := even
  have f := formula 1 (-m)
  rw [Int.cast_one, one_mul, Int.cast_neg, ← sub_eq_add_neg] at f
  have hp := pos _ (sub_ne_zero.mpr (nonscalar m))
  nlinarith

end Q484.Crystal
