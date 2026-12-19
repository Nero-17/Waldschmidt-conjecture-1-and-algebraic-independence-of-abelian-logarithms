import Q484.MixedSlots.ThreeShiftJointBudgetN6

namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftLedgerBoxesN7 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (raw trim : Matrix X X ℂ) (basis : Matrix X Y ℂ)
    (box : Y → Y → Prop) (small : Matrix X X ℂ → Prop) (bounded : Matrix Y Y ℂ → Prop)
    {R a b : ℕ}
    (deleted : (raw - trim).rank * R^31 ≤ b * Fintype.card X)
    (boxes : ∃ (inv : Matrix Y X ℂ) (err : Matrix X X ℂ) (block Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (trim - err) * basis = block + Z ∧
      (∀ x y, box x y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card X ∧ small err ∧ bounded block) :
    ∃ (inv : Matrix Y X ℂ) (err : Matrix X X ℂ) (block Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (raw - err) * basis = block + Z ∧
      (∀ x y, box x y → block x y = 0) ∧
      Z.rank * R^31 ≤ (a+b) * Fintype.card X ∧ small err ∧ bounded block := by
  obtain ⟨inv, err, block, Z, hi, he, hb, hz, hs, hm⟩ := boxes
  refine ⟨inv, err, block, Z + inv * (raw - trim) * basis, hi, ?_, hb, ?_, hs, hm⟩
  · rw [← add_assoc, ← he, ← Matrix.add_mul, ← Matrix.mul_add]
    rw [show trim - err + (raw - trim) = raw - err by abel]
  · have hd : (inv * (raw - trim) * basis).rank ≤ (raw - trim).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    refine (Nat.mul_le_mul_right _ ((Q484.Tensor.rankSumBound _ _).trans
      (Nat.add_le_add le_rfl hd))).trans ?_
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add hz deleted

#print axioms threeShiftLedgerBoxesN7
end Q484.MixedSlots
