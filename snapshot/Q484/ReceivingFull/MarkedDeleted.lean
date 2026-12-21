import Q484.Scales.Absorption

namespace Q484.ReceivingFull
open Filter Q484.Scales

theorem marked_deleted {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k)
    (C : ℕ) :
    ∀ᶠ j in atTop, ∀ {A I G : Type} [Fintype A] [Fintype I] [Fintype G] (_ : G ≃ A),
      ((Fintype.card I * ((C * Nat.card A) / (m j ^ k)^2) : ℕ) : ℝ) * smoothR (m j)^31 ≤
        (Fintype.card (I × G) : ℝ) * 1 := by
  filter_upwards [h.absorb k C 0 ((31 : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num),
    (h.D_m 1 (show (0 : ℝ) < 1 by norm_num)).def (show (0 : ℝ) < 1 by norm_num),
    h.m_top.eventually (eventually_ge_atTop 1)] with j hc hd hm
  rw [Real.rpow_zero, mul_one, Real.rpow_natCast, Real.rpow_one] at hc
  rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hd
  have hn : m j ≤ (m j ^ k)^2 := by
    rw [← pow_mul]
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ k * 2 by omega)
  have hb : (C : ℝ) * smoothR (m j)^31 ≤ (((m j ^ k)^2 : ℕ) : ℝ) :=
    (hc.trans hd).trans (Nat.cast_le.mpr hn)
  intro A I G _ _ _ e
  rw [Nat.cast_mul, mul_assoc, Fintype.card_prod, Fintype.card_congr e, Nat.cast_mul, mul_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 1) (hm.trans hn)) :
    (0 : ℝ) < (((m j ^ k)^2 : ℕ) : ℝ))
  have hq := Nat.div_mul_le_self (C * Nat.card A) ((m j ^ k)^2)
  have hq' := (Nat.cast_le (α := ℝ)).mpr hq
  rw [Nat.cast_mul, Nat.cast_mul] at hq'
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hq' (pow_nonneg (smoothR_pos _).le 31)).trans ?_
  rw [Nat.card_eq_fintype_card, mul_comm (C : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end Q484.ReceivingFull
