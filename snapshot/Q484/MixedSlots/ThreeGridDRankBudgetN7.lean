import Q484.MixedFull.CommonRankBudget

namespace Q484.Crystal.NeroFirstCopy
open Q484.Mixed

theorem threeGridDRankBudgetN7 {F X : Type} [Field F] [Fintype X] [DecidableEq X]
    (proj trim : Matrix X X F) {R : ℝ} (hR : 1 ≤ R)
    {deleted c s : ℕ}
    (hd : deleted * ⌊R⌋₊ ^ 40 ≤ Fintype.card X)
    (hp : ((1 - proj).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2 * (c : ℝ)))
    (ht : ((1 - trim).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2 * (s : ℝ))) :
    (deleted + (1-proj).rank + 2*(1-trim).rank) * ⌊R⌋₊^31 ≤
      (1+2*c+4*s) * Fintype.card X := by
  have hfloor : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hdel := (Nat.mul_le_mul_left deleted
    (pow_le_pow_right₀ hfloor (show 31 ≤ (40 : ℕ) by decide))).trans hd
  have hproj := commonRankFloor (zero_le_one.trans hR) hp
  have htrim := commonRankFloor (zero_le_one.trans hR) ht
  calc
    _ = deleted * ⌊R⌋₊^31 + (1-proj).rank * ⌊R⌋₊^31 +
        2 * ((1-trim).rank * ⌊R⌋₊^31) := by ring
    _ ≤ Fintype.card X + 2*c*Fintype.card X + 2 * (2*s*Fintype.card X) :=
      Nat.add_le_add (Nat.add_le_add hdel hproj) (Nat.mul_le_mul_left 2 htrim)
    _ = _ := by ring

theorem threeGridDDeletedBudgetN7 {I J : Type} [Fintype I] [Fintype J]
    (bad : Finset I) {R deleted : ℕ}
    (hd : deleted ≤ Fintype.card J * bad.card)
    (hb : bad.card * R^40 ≤ Fintype.card I) :
    deleted * R^40 ≤ Fintype.card (J × I) := by
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ hd).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hb)

#print axioms threeGridDRankBudgetN7
#print axioms threeGridDDeletedBudgetN7
end Q484.Crystal.NeroFirstCopy
