import Mathlib

namespace Q484.QuantTheta
set_option maxHeartbeats 1200000

theorem receivingDeleted (J : Type) [Fintype J] {G W V Ω : Type} [Fintype G] [Fintype W]
    (e₀ : G ≃ W) (badSet : Finset W) (except : V → Ω → Finset W)
    {R : ℝ} (hr : (2:ℝ)^40 ≤ R)
    (hbad : badSet.card * ⌊R⌋₊^40 ≤ Fintype.card W)
    (hex : ∀ v u, (except v u).card * ⌊R⌋₊^40 ≤ Fintype.card W) :
    let bad := Fintype.card J * badSet.card
    let deleted := Fintype.card J * (Fintype.card W / ⌊R⌋₊^40)
    (∀ v u, Fintype.card J * (except v u).card ≤ deleted) ∧
    (bad:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card (J × G) ∧
    (deleted:ℝ)*R^31 ≤ (Fintype.card (J × G):ℝ)*1 := by
  intro bad deleted
  have hr1 : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 2^40).trans hr
  have hr0 := zero_lt_one.trans_le hr1
  have hf : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hr1)
  have hf' : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hf
  have hp := pow_pos (by omega : 0 < ⌊R⌋₊) 40
  have hpow : R^31 ≤ (⌊R⌋₊:ℝ)^40 := by
    have hR : R ≤ 2*(⌊R⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one R]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^40)
    calc
      (2:ℝ)^40 * R^31 ≤ R^9 * R^31 :=
        mul_le_mul_of_nonneg_right (hr.trans (le_self_pow₀ hr1 (by decide))) (by positivity)
      _ = R^40 := (pow_add R 9 31).symm
      _ ≤ (2*(⌊R⌋₊:ℝ))^40 := pow_le_pow_left₀ hr0.le hR _
      _ = _ := mul_pow _ _ _
  have hd : deleted * ⌊R⌋₊^40 ≤ Fintype.card (J × G) := by
    rw [Fintype.card_prod, Fintype.card_congr e₀]
    unfold deleted
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hd' : (deleted:ℝ)*R^31 ≤ (Fintype.card (J × G):ℝ) :=
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans (by exact_mod_cast hd)
  refine ⟨fun v u => Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hp).mpr (hex v u)),
    ?_, by simpa only [mul_one] using hd'⟩
  have hbd : bad ≤ deleted := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hp).mpr hbad)
  rw [one_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul (Nat.cast_le.mpr hbd) (pow_le_pow_right₀ hr1 (by decide : 30 ≤ 31))
    (by positivity) (Nat.cast_nonneg _)).trans hd'

#print axioms receivingDeleted
end Q484.QuantTheta


