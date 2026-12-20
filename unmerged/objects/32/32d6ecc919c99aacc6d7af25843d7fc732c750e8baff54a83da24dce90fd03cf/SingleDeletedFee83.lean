import Q484.SignedFull.ActualTrimFee

namespace Q484.Signed
open Q484.Smooth

/-- One common jet-row allowance for all receiving places and frequencies.
The auxiliary integer used in the count is independent of the torsion order. -/
theorem singleDeletedFee83 {I W S : Type} [Fintype I] (d J : ℕ)
    (except : W → S → Finset I) {R : ℝ} (hr : 32 ≤ R)
    (h : ∀ v u, (except v u).card * ⌊R⌋₊^40 ≤ Fintype.card I) :
    let Y := JetIndex d J × I
    let deleted := ⌊(Fintype.card Y:ℝ)/R^31⌋₊
    (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
    (deleted:ℝ)*R^31 ≤ Fintype.card Y := by
  have hR : 0 < R := by linarith
  have hn : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hhalf : R ≤ 2 * (⌊R⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one R]
  have hp : (2:ℝ)^40 ≤ R^9 := by
    exact le_trans (by norm_num : (2:ℝ)^40 ≤ 32^9) (pow_le_pow_left₀ (by norm_num) hr 9)
  have hpow : R^31 ≤ (⌊R⌋₊ : ℝ)^40 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^40)
    calc
      _ ≤ R^9 * R^31 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = R^40 := (pow_add R 9 31).symm
      _ ≤ (2 * (⌊R⌋₊ : ℝ))^40 := pow_le_pow_left₀ hR.le hhalf 40
      _ = _ := mul_pow _ _ _
  refine actualDeletedRows (N := ⌊R⌋₊^20) d J 1 except (pow_pos hn _) ?_ R hR ?_
  · intro v u
    rw [← pow_mul, one_mul, Nat.card_eq_fintype_card]
    exact h v u
  · rw [Nat.cast_one, one_mul, Nat.cast_pow, ← pow_mul]
    exact hpow

#print axioms singleDeletedFee83
end Q484.Signed
