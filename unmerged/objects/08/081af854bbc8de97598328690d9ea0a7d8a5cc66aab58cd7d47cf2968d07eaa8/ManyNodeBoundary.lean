import Q484.JointCrystal.ManyNodeGap

namespace Q484.JointCrystal
open Q484.Compression
open scoped Classical

theorem manyNodeBoundary {ι J L P η : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] [Fintype L] [Fintype P]
    (n : ι → ℕ) (r B size : ℕ) (hn : ∀ i, 0 < n i) (hr : B ≤ r)
    (δ : L → η → J → ι → ℤ) (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (hs : ∀ l, ∀ k ∈ indices l, ∀ j i, B * (δ l k j i).natAbs ≤ n i)
    (mass : ℕ) (hmass : ∀ l, (∑ k ∈ indices l, (Q l k).rank) ≤ mass) :
    let cost := fun l =>
      ∑ k ∈ indices l, (∑ j, (paddedExceptions n (δ l k j) r).card *
        ∏ _j ∈ Finset.univ.erase j, size) * (Q l k).rank
    B * Finset.univ.sup cost ≤
      (∑ j : J, (1 + Fintype.card ι) * (r * Fintype.card (faceBox n)) *
        ∏ _j ∈ Finset.univ.erase j, size) * mass := by
  intro cost
  let C := ∑ j : J, (1 + Fintype.card ι) * (r * Fintype.card (faceBox n)) *
        ∏ _j ∈ Finset.univ.erase j, size
  by_cases hB : B = 0
  · simp [hB]
  rw [Nat.mul_comm B,← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hB)]
  apply Finset.sup_le
  intro l _
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hB),Nat.mul_comm _ B]
  refine le_trans ?_ (Nat.mul_le_mul_left C (hmass l))
  unfold cost C
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (grid_boundary n (δ l k j) r B hn hr (hs l k hk j))

end Q484.JointCrystal
