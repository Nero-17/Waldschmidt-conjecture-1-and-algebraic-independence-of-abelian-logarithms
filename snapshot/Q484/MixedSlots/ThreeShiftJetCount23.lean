import Q484.MixedSlots.ThreeShiftMaskedRank23
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical

theorem threeShiftJetCount23 {G : Type} [Fintype G] [AddGroup G] [DecidableEq G]
    (sample bad : Finset G) (R c : ℕ)
    (size : R^31 ≤ sample.card)
    (hits : ∀ x : G, (sample.filter fun y => x + y ∈ bad).card ≤ c)
    (d J : ℕ) :
    bad.card * R^31 ≤ c * Fintype.card G ∧
    ((Finset.univ : Finset (JetIndex d J)) ×ˢ bad).card * R^31 ≤
      c * Fintype.card (JetIndex d J × G) := by
  have count : bad.card * R^31 ≤ c * Fintype.card G := by
    calc
      _ ≤ bad.card * sample.card := Nat.mul_le_mul_left _ size
      _ = ∑ _y ∈ sample, bad.card := by simp [Nat.mul_comm]
      _ = ∑ y ∈ sample, ∑ x : G, if x + y ∈ bad then 1 else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have h := Equiv.sum_comp (Equiv.addRight y)
          (fun z : G => if z ∈ bad then (1 : ℕ) else 0)
        refine Eq.trans ?_ h.symm
        simp [← Finset.sum_filter]
      _ = ∑ x : G, (sample.filter fun y => x + y ∈ bad).card := by
        rw [Finset.sum_comm]
        simp [← Finset.sum_filter]
      _ ≤ ∑ _x : G, c := Finset.sum_le_sum fun x _ => hits x
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨count,?_⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.mul_assoc,
    Nat.mul_left_comm c]
  exact Nat.mul_le_mul_left _ count

#print axioms threeShiftJetCount23
end Q484.MixedSlots
