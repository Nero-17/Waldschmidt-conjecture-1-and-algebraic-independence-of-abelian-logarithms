import Mathlib

open Filter
namespace Q484.Unnumbered

theorem approx_lower_tendsto :
    Tendsto (fun q : ℕ => (2:ℝ) ^ Real.sqrt (Real.log q / Real.log 2)) atTop atTop := by
  exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1:ℝ) < 2)).comp
    (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (Real.log_pos (by norm_num : (1:ℝ) < 2))))

theorem approx_level {p : ℕ} (hp : p.Prime) :
    ∀ᶠ q : ℕ in atTop, ∃ m : ℕ, m.Coprime p ∧
      (2:ℝ) ^ Real.sqrt (Real.log q / Real.log 2) ≤ m ∧ (m:ℝ) ≤ 2 ^ (1 + Real.sqrt (Real.log q / Real.log 2)) := by
  filter_upwards [approx_lower_tendsto.eventually (eventually_ge_atTop 2)] with q hq
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  let x := (2:ℝ) ^ Real.sqrt (Real.log q / Real.log 2)
  change 2 ≤ x at hq
  let n := ⌈x⌉₊
  have hn : x ≤ n := Nat.le_ceil x
  have ht : (n:ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  change ∃ m : ℕ, m.Coprime p ∧ x ≤ m ∧ (m:ℝ) ≤ 2 * x
  by_cases h : p ∣ n
  · have hh : ¬ p ∣ n + 1 := by
      intro hd
      exact hp.not_dvd_one ((Nat.dvd_add_right h).mp hd)
    refine ⟨n+1, (hp.coprime_iff_not_dvd.mpr hh).symm, ?_, ?_⟩ <;> push_cast <;> linarith
  · exact ⟨n, (hp.coprime_iff_not_dvd.mpr h).symm, hn, by linarith⟩

end Q484.Unnumbered

