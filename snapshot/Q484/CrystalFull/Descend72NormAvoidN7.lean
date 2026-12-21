import Mathlib

namespace Q484.CrystalFull

theorem descend72NormAvoidN7 {k ι : Type*} [Field k] [Infinite k] [Finite ι]
    (Y Z : ι → k) (atInfinity : ∀ p, Z p = 0 → Y p ≠ 0) :
    ∃ b : k, ∀ p, Y p + b * Z p ≠ 0 := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun p => -Y p / Z p)).exists_notMem
  refine ⟨b, ?_⟩
  intro p h
  by_cases hz : Z p = 0
  · exact atInfinity p hz (by simpa only [hz, mul_zero, add_zero] using h)
  · apply hb
    refine ⟨p, (div_eq_iff hz).mpr ?_⟩
    change -Y p = b * Z p
    linear_combination -h

/-- The same coefficient works over every kernel point and every translate
by a point of the support of the kernel. -/
theorem descend72NormAvoidKernelN7 {k G : Type*} [Field k] [Infinite k] [AddGroup G]
    (H : AddSubgroup G) [Finite H] (Y Z : G → k)
    (atInfinity : ∀ p ∈ H, Z p = 0 → Y p ≠ 0) :
    ∃ b : k, ∀ p ∈ H, ∀ q ∈ H, Y (p + q) + b * Z (p + q) ≠ 0 := by
  obtain ⟨b, hb⟩ := descend72NormAvoidN7
    (fun r : H × H => Y (r.1.val + r.2.val))
    (fun r : H × H => Z (r.1.val + r.2.val))
    (fun r => atInfinity _ (H.add_mem r.1.property r.2.property))
  exact ⟨b, fun p hp q hq => hb (⟨p, hp⟩, ⟨q, hq⟩)⟩

#print axioms descend72NormAvoidN7
#print axioms descend72NormAvoidKernelN7
end Q484.CrystalFull
