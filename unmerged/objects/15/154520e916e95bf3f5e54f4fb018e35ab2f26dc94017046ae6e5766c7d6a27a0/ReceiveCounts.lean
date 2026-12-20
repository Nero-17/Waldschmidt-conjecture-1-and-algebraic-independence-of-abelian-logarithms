import Q484.Scales.Absorption

namespace Q484.QuantTheta
open Q484.Scales Filter

theorem receiveCounts {m aux : ℕ → ℕ} (h : PaperScale m aux) {k : ℕ} (hk : 2 ≤ k)
    (Cbad : ℕ) :
    ∀ᶠ j in atTop,
    let N := (m j)^k
    ∀ M cardinal : ℕ, M * N^2 ≤ Cbad * cardinal →
      M * ⌊smoothR (m j)⌋₊^40 ≤ cardinal := by
  filter_upwards [h.precision_square 0 ((40:ℕ):ℝ), h.m_top.eventually (eventually_ge_atTop 2),
    h.m_top.eventually (eventually_ge_atTop Cbad)] with j hr hm hc
  intro N M cardinal hbad
  have hr' : (m j:ℝ) * smoothR (m j)^40 ≤ (m j:ℝ)^2 := by
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast] using hr
  have hsmall : Cbad * ⌊smoothR (m j)⌋₊^40 ≤ (m j)^2 := by
    have hh := (mul_le_mul (Nat.cast_le.mpr hc)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (smoothR_pos (m j)).le) 40)
      (by positivity) (Nat.cast_nonneg _)).trans hr'
    exact_mod_cast hh
  have hpow : Cbad * ⌊smoothR (m j)⌋₊^40 ≤ N^2 :=
    hsmall.trans (Nat.pow_le_pow_left (Nat.le_self_pow (by omega : k ≠ 0) (m j)) 2)
  have hN : 0 < N := pow_pos (by omega : 0 < m j) k
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hN 2)
  calc
    M * ⌊smoothR (m j)⌋₊^40 * N^2 = M * N^2 * ⌊smoothR (m j)⌋₊^40 := by ac_rfl
    _ ≤ Cbad * cardinal * ⌊smoothR (m j)⌋₊^40 := Nat.mul_le_mul_right _ hbad
    _ = cardinal * (Cbad * ⌊smoothR (m j)⌋₊^40) := by ac_rfl
    _ ≤ cardinal * N^2 := Nat.mul_le_mul_left _ hpow

theorem receiveNonempty {m aux : ℕ → ℕ} (h : PaperScale m aux) :
    ∀ᶠ j in atTop, Nonempty (Fin ⌈X (m j)^3⌉₊) := by
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 1)] with j hj
  have hm : 1 < (m j:ℝ) := by exact_mod_cast hj
  have hx : 0 < X (m j) := div_pos (Real.log_pos hm) (Real.log_pos (by norm_num))
  exact ⟨⟨0,Nat.ceil_pos.mpr (pow_pos hx 3)⟩⟩

#print axioms receiveCounts
#print axioms receiveNonempty
end Q484.QuantTheta
