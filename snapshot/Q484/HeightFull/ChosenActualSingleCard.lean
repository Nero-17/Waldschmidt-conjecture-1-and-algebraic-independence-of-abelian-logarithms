import Q484.Scales.CoordinateSize
import Q484.Tensor.CapacityLimits
import Q484.Scales.LogScale

namespace Q484.Height
open Q484.Scales Q484.Smooth Filter
open scoped Classical

theorem chosenActualSingleCard {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (d k : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ i in atTop, let m := seq i
    ∀ [NeZero (m^k)] (e : ℕ),
      (Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) : ℝ) ≤
        (2 : ℝ)^(((m : ℝ)*(deg i : ℝ)^e)*smoothR m^A) := by
  filter_upwards [Q484.Tensor.capacity_limits scale zero_lt_one,
    scale.m_top.eventually (smooth_top.eventually (eventually_ge_atTop (1 + ((2*d+k*d : ℕ) : ℝ))))]
      with i lim hr
  intro m _ e
  have hj : jetOrder m ≤ m^2 := Nat.le_of_succ_le lim.2.2.2.1
  have hd : (1 : ℝ) ≤ deg i := by
    exact_mod_cast (show 1 ≤ deg i from le_trans (by decide : 1 ≤ 2) lim.1)
  have hc : Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ≤
      2^(m*(2*d+k*d)) := by
    rw [Fintype.card_prod, Fintype.card_congr (Multiplicative.toAdd :
      Multiplicative (Fin d → ZMod (m^k)) ≃ (Fin d → ZMod (m^k))),
      Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le (2*d+k*d))
    rw [pow_add, pow_mul m 2, pow_mul m k]
    exact Nat.mul_le_mul ((coordinate_jet_bound d _).trans (Nat.pow_le_pow_left hj d)) le_rfl
  have hr' : 1 + ((2*d+k*d : ℕ) : ℝ) ≤ smoothR m := hr
  have hr1 : 1 ≤ smoothR m := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hr'
  have he : ((2*d+k*d : ℕ) : ℝ) ≤ smoothR m ^ A :=
    (le_add_of_nonneg_left zero_le_one).trans (hr'.trans
      ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hr1 hA)))
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  exact mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hd))
    he (Nat.cast_nonneg _) (by positivity)

#print axioms chosenActualSingleCard
end Q484.Height
