import Q484.SignedFull.SingleTowerLift43
namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerBudgetWithReserve {J G F : Type} [Fintype J] [Fintype G]
    [Field F] [DecidableEq (J × G)] {R : ℝ} (hr : 8 ≤ R)
    {c s : ℕ} (hc : 2 + 2*(c:ℝ) + 4*(s:ℝ) ≤ R)
    (lift T : Matrix (J × G) (J × G) F)
    (hl : (lift.rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    (lift.rank : ℝ) ≤ (Fintype.card (J × G) : ℝ) / R^30 ∧
    (lift.rank : ℝ) + ((1-T).rank : ℝ) +
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ) ≤
      (Fintype.card (J × G) : ℝ) / R^30 := by
  have hfloor : (7 : ℝ) ≤ (⌊R⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one R]
  have hR : 1 ≤ R := by linarith
  have h4 : R^4 ≤ (⌊R⌋₊ : ℝ)^5 := by
    calc
      R^4 ≤ ((3 / 2 : ℝ) * (⌊R⌋₊ : ℝ))^4 :=
        pow_le_pow_left₀ (by linarith) (by linarith [Nat.lt_floor_add_one R]) _
      _ = (3 / 2 : ℝ)^4 * (⌊R⌋₊ : ℝ)^4 := mul_pow _ _ _
      _ ≤ (⌊R⌋₊ : ℝ) * (⌊R⌋₊ : ℝ)^4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (⌊R⌋₊ : ℝ)^5 := by ring
  have hp : R^31 ≤ (⌊R⌋₊ : ℝ)^40 := by
    calc
      R^31 ≤ R^32 := pow_le_pow_right₀ hR (by decide)
      _ = (R^4)^8 := by ring
      _ ≤ ((⌊R⌋₊ : ℝ)^5)^8 := pow_le_pow_left₀ (by positivity) h4 _
      _ = (⌊R⌋₊ : ℝ)^40 := by ring
  have hd : ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ) *
      (⌊R⌋₊ : ℝ)^40 ≤ (Fintype.card (J × G) : ℝ) := by
    rw [Fintype.card_prod]
    exact_mod_cast (show Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) * ⌊R⌋₊^40 ≤
        Fintype.card J * Fintype.card G by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have hb := (mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J * (Fintype.card G / ⌊R⌋₊^40)))).trans hd
  have hpos : 0 < R := by linarith
  have hcost := mul_le_mul_of_nonneg_left hc
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (J × G)))
  suffices h : (lift.rank : ℝ) + ((1-T).rank : ℝ) +
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ) ≤
      (Fintype.card (J × G) : ℝ) / R^30 by
    exact ⟨le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) h, h⟩
  apply (le_div_iff₀ (by positivity : 0 < R^30)).mpr
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, ← pow_succ]
  linarith only [hl, ht, hb, hcost]

end Q484.CompareFull.Split
