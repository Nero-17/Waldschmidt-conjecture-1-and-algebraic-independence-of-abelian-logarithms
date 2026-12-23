import U25_Lattice

namespace Q484.Tensor.U25

open Filter

theorem budget :
    ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (hm : m ∣ N),
      1 ≤ height m ∧
      (∏ j, ‖fun k => (rectFive (height m) j k : ℝ)‖) = (height m : ℝ) ∧
      scale m ^ ((1 : ℝ) / 4 + 2 * (1 / (100 * 9 * 2)) * 2 * 5) *
        (∏ j, ‖fun k => (rectFive (height m) j k : ℝ)‖) ≤
        ((rectSubgroup hm (height m) ⊔
          (rectLattice (height m)).map (rectReduce N)).index : ℝ) := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ)^400)] with m hlarge
  intro N hN hm
  have hpos : 0 < m := lt_of_lt_of_le (by positivity) hlarge
  letI : NeZero m := ⟨hpos.ne'⟩
  have hpow : (2 : ℝ)^400 ≤ (m : ℝ) := by exact_mod_cast hlarge
  have hl : 400 ≤ Real.log m / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hn : 1 ≤ ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hh : 1 ≤ height m := by
    have h := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) hn
    unfold height
    omega
  obtain ⟨_, _, _, hi, _, hc⟩ := lattice hm
  refine ⟨hh, hc hh, ?_⟩
  rw [hi, hc hh]
  unfold scale height
  push_cast
  exact rect_price (m := (m : ℝ)) (Nat.cast_pos.mpr hpos) hl (by norm_num)

end Q484.Tensor.U25
