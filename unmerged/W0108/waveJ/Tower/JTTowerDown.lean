import JTTowerDefect
import JTTowerPerm
namespace Q484.Local
theorem towerReceiverPhysicalBound {W I F : Type} [Field F] [DecidableEq I] [Fintype I]
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (U : Matrix I I F) (p : W → Equiv.Perm I) (bad : W → Finset I) (R : ℝ)
    (q c : ℕ) (hq : 0 < q) (rows : ∀ w, q^2 * (bad w).card ≤ Fintype.card I * c)
    (room : c * ⌊R⌋₊^40 ≤ q^2)
    (hU : ∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 R) :
    ∀ w, ((bad w).image (p w).symm).card * ⌊R⌋₊^40 ≤ Fintype.card I ∧
      (∀ i, i ∈ (bad w).image (p w).symm ↔ p w i ∈ bad w) ∧
      ∀ i j, ‖algebraMap F (K w) (waveShear (p w) U i j)‖ ≤ max 1 R := by
  intro w
  obtain ⟨hc, hm, hb⟩ := towerReceiverTransfer K U p bad R hU w
  refine ⟨?_, hm, hb⟩
  rw [hc]
  exact Q484.Mixed.towerPhysicalMarkedCount (bad w) q c R hq (rows w) room

theorem towerPhysicalUnionRoom (p c : ℕ) (R : ℝ)
    (hr : 8 ≤ R) (hp : R^31 ≤ (p : ℝ))
    (hc : 2 * c ≤ ⌊R⌋₊^22) :
    (c+c) * ⌊R⌋₊^40 ≤ p^2 := by
  have hf : ⌊R⌋₊^31 ≤ p := by
    have h : (⌊R⌋₊ : ℝ)^31 ≤ (p : ℝ) :=
      (pow_le_pow_left₀ (by positivity)
        (Nat.floor_le (by linarith : 0 ≤ R)) 31).trans hp
    exact_mod_cast h
  calc
    _ ≤ ⌊R⌋₊^22 * ⌊R⌋₊^40 :=
      Nat.mul_le_mul_right _ (by simpa only [two_mul] using hc)
    _ = (⌊R⌋₊^31)^2 := by ring
    _ ≤ p^2 := Nat.pow_le_pow_left hf 2
end Q484.Local
