import Q484.MixedSlots.ThreeShiftLedgerZeroCountN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.FourierCut
open scoped Classical

theorem threeShiftEdgeCount23 {K L A ι : Type} [Fintype ι]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {N d R a : ℕ} [NeZero N] {E : ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (slot : ι → Fin 2 ↪ Fin d)
    (budget : Fintype.card ι * R^31 ≤ a * N^2) :
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * R^31 ≤ a * Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      ∀ x, x ∉ bad ↔ ∀ i, threeGridBettiSlotPointN7 betti t slot (t x) i ≠ 0 := by
  obtain ⟨_, bad, count, mem, _⟩ := threeShiftLedgerZeroCountN7 betti t slot
  refine ⟨bad, ?_, fun x => ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos N) 2)
    calc
      _ = bad.card * N^2 * R^31 := by ring
      _ ≤ _ := Nat.mul_le_mul_right (R^31) count
      _ = Fintype.card ι * R^31 * Fintype.card (Multiplicative (Fin d → ZMod N)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ budget
      _ = _ := by ring
  · simp only [mem, not_exists]

#print axioms threeShiftEdgeCount23
end Q484.MixedSlots
