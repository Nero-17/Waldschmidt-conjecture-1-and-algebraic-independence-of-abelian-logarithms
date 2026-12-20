import Mathlib
namespace Q484.CompareFull.Split
theorem singleMaskedDelete26 (J : Type) [Fintype J] {G V : Type} [Fintype G]
    {R : ℝ} (hr : 8 ≤ R) (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card G) :
    let deleted := Fintype.card J * (Fintype.card G / ⌊R⌋₊^40)
    (deleted:ℝ) * R^31 ≤ Fintype.card (J × G) ∧
    ∀ v, ((Finset.univ (α := J)) ×ˢ except v).card ≤ deleted := by
  intro deleted
  have hf : 0 < ⌊R⌋₊^40 := pow_pos (Nat.floor_pos.mpr (by linarith)) _
  constructor
  · have h : R^31 ≤ (⌊R⌋₊:ℝ)^40 := by
      calc
        R^31 ≤ R^31 * ((3/4:ℝ)^40 * R^9) := by
          apply le_mul_of_one_le_right (by positivity)
          have h₉ : (8:ℝ)^9 ≤ R^9 := by gcongr
          linarith only [h₉]
        _ = (3/4 * R)^40 := by ring
        _ ≤ _ := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Nat.lt_floor_add_one R]
    unfold deleted
    rw [Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    exact_mod_cast Nat.div_mul_le_self (Fintype.card G) (⌊R⌋₊^40)
  · intro v
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hf).mpr (count v))
#print axioms singleMaskedDelete26
end Q484.CompareFull.Split
