import JQTowerSample
namespace Q484.Mixed
open NumberField
open scoped NumberField Classical

theorem towerSampleUniformCard {F I : Type} [Field F] [NumberField F] [Fintype I]
    {R : ℝ} (hr : 8 ≤ R)
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (support : Finset (FinitePlace F))
    (hf : ∀ l ∈ support, (bad l).card * ⌊R⌋₊^40 ≤ Fintype.card I)
    (ha : ∀ w, (bad' w).card * ⌊R⌋₊^40 ≤ Fintype.card I) :
    (∀ l ∈ support, (bad l).card ≤ Fintype.card I / ⌊R⌋₊^40) ∧
    (∀ w, (bad' w).card ≤ Fintype.card I / ⌊R⌋₊^40) := by
  have h : 0 < ⌊R⌋₊^40 := pow_pos (Nat.floor_pos.mpr (by linarith : 1 ≤ R)) _
  exact ⟨fun l hl => (Nat.le_div_iff_mul_le h).mpr (hf l hl),
    fun w => (Nat.le_div_iff_mul_le h).mpr (ha w)⟩
end Q484.Mixed
