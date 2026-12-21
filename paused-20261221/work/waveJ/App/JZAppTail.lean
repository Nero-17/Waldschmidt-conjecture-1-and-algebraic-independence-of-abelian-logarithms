import JTAppTail
namespace Q484.JAppHetero
open Real Filter
open scoped Topology

/- Appendix B 5173–5189. Keep the exact binary threshold and the sweep prefactor. -/
theorem amplified_tail_le25 {l ε A R : ℝ} (n : ℕ) (he : 0 ≤ ε)
    (h : A / 2 + (n : ℝ) * (logb 2 (1 + 3 * ε) - l) ≤ -R) :
    (2 : ℝ) ^ (A / 2) *
      (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ)) ≤ (2 : ℝ) ^ (-R) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hp : 0 < 1 + 3 * ε := by positivity
  refine (mul_le_mul_of_nonneg_left (strict_binomial_tail25 n l ε he)
    (Real.rpow_nonneg htwo.le (A / 2))).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hp.ne', Real.log_rpow htwo,
    Real.log_rpow htwo, Real.log_rpow htwo]
  have hh := mul_le_mul_of_nonneg_right h hlog.le
  unfold Real.logb at hh
  rw [add_mul, mul_assoc (n : ℝ), sub_mul, div_mul_cancel₀ _ hlog.ne'] at hh
  linarith only [hh]

theorem amplified_tail_decay25 {l ε : ℝ} (he : 0 ≤ ε)
    (hl : logb 2 (1 + 3 * ε) < l) (n : ℕ → ℕ) (A : ℕ → ℝ)
    (hn : Tendsto (fun i => (n i : ℝ) / (i : ℝ)) atTop atTop)
    (C : ℝ) (hA : ∀ᶠ i in atTop, A i ≤ C * i) (r : ℝ) :
    ∀ᶠ i in atTop, (2 : ℝ) ^ (A i / 2) *
      (∑ j ∈ (Finset.range (n i+1)).filter (fun j : ℕ => l * n i < (j : ℝ)),
        ε ^ j * (1 + ε) ^ (n i-j) * ((n i).choose j : ℝ)) ≤
        (2 : ℝ) ^ (-(r * i)) := by
  have hg := sub_pos.mpr hl
  filter_upwards [hA, eventually_gt_atTop (0 : ℕ),
    hn.eventually (eventually_ge_atTop ((r + C / 2) / (l - logb 2 (1 + 3 * ε))))]
    with i ha hi hb
  apply amplified_tail_le25 (n i) he
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hq := (div_le_iff₀ hg).mp hb
  have ht := mul_le_mul_of_nonneg_right hq hi'.le
  rw [mul_right_comm ((n i : ℝ) / i), div_mul_cancel₀ _ hi'.ne'] at ht
  linarith only [ha, ht]
end Q484.JAppHetero
