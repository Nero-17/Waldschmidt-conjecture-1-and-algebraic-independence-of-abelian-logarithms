import JMTowerChart
namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerPaidChart46Budget {J G F : Type} [Fintype J] [Fintype G]
    [Field F] [DecidableEq (J × G)] {R : ℝ} (hr : 8 ≤ R)
    {c s : ℕ} (hc : 2 + 2*(c:ℝ) + 4*(s:ℝ) ≤ R)
    (exc : Finset G) (count : exc.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card G)
    (lift T : Matrix (J × G) (J × G) F)
    (hl : (lift.rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    (lift.rank : ℝ) + ((1-T).rank : ℝ) +
      ((Fintype.card J * exc.card : ℕ) : ℝ) ≤ (Fintype.card (J × G) : ℝ) / R^30 := by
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
  have hd : ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ) *
      (⌊R⌋₊ : ℝ)^40 ≤ (Fintype.card (J × G) : ℝ) := by
    rw [Fintype.card_prod]
    exact_mod_cast (show Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) * ⌊R⌋₊^40 ≤
        Fintype.card J * Fintype.card G by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have hrows : ((Fintype.card J * exc.card : ℕ) : ℝ) * (⌊R⌋₊ : ℝ)^40 ≤
      2 * (Fintype.card (J × G) : ℝ) := by
    rw [Fintype.card_prod]
    exact_mod_cast (show Fintype.card J * exc.card * ⌊R⌋₊ ^ 40 ≤
        2 * (Fintype.card J * Fintype.card G) by
      rw [Nat.mul_assoc, Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left _ count)
  have h8 : 8 * R^31 ≤ (⌊R⌋₊ : ℝ)^40 := by
    calc
      _ ≤ R * R^31 := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = R^32 := by ring
      _ ≤ ((⌊R⌋₊ : ℝ)^5)^8 := by
        rw [show R^32 = (R^4)^8 by ring]
        exact pow_le_pow_left₀ (by positivity) h4 _
      _ = _ := by ring
  have hsmall := (mul_le_mul_of_nonneg_left h8
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J * exc.card))).trans hrows
  have hdel := (mul_le_mul_of_nonneg_left h8
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J * (Fintype.card G / ⌊R⌋₊^40)))).trans hd
  have hpos : 0 < R := by linarith
  have hcost := mul_le_mul_of_nonneg_left hc
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (J × G)))
  apply (le_div_iff₀ (by positivity : 0 < R^30)).mpr
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, ← pow_succ, show (30 : ℕ)+1 = 31 by rfl]
  simp only [mul_add, add_mul, ← mul_assoc] at hl ht hsmall hdel hcost ⊢
  linarith! only [hl, ht, hsmall, hdel, hcost, Nat.cast_nonneg (α := ℝ) (Fintype.card (J × G))]
end Q484.CompareFull.Split
