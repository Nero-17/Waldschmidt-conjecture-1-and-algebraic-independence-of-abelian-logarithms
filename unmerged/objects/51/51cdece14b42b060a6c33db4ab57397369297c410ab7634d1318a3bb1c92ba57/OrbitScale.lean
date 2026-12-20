import Q484.Scales.PrimeSet

namespace Q484.Scales
open Filter

theorem orbit_pool_budget {b d : ℕ} {j : ℕ → ℕ} {c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hj : ∀ᶠ t in atTop, j t < d)
    (pool : ℕ → Finset ℕ)
    (hs : ∀ᶠ t in atTop, c * (window b t (j t) : ℝ) / Real.log (window b t (j t)) ≤
      (pool t).card) (q A : ℕ) :
    ∀ᶠ t in atTop, 2 * (q + count b t (j t) * A) ≤ (pool t).card ∧
      16 * count b t (j t) ≤ (pool t).card := by
  let B : ℕ := 16 + 2 * (q + A)
  have hB : 0 < (B : ℝ) / c := by unfold B; positivity
  have surplus : ∀ᶠ t in atTop, (B : ℝ) / c * (1 + (count b t (j t) : ℝ)) ≤
      (window b t (j t) : ℝ) / Real.log (window b t (j t)) := by
    refine along_stages hj (P := fun t i => (B : ℝ) / c * (1 + (count b t i : ℝ)) ≤
      (window b t i : ℝ) / Real.log (window b t i)) ?_
    intro i _
    simpa only [count, window, Nat.cast_pow] using
      eventually_surplus b (step b i) hb (step_pos hb i) _ hB
  filter_upwards [hs, surplus] with t ht h
  rw [mul_div_assoc] at ht
  have hm := (mul_le_mul_of_nonneg_left h hc.le).trans ht
  rw [← mul_assoc, mul_comm c ((B : ℝ) / c), div_mul_cancel₀ _ hc.ne'] at hm
  have hn : B * (1 + count b t (j t)) ≤ (pool t).card := by exact_mod_cast hm
  unfold B at hn
  constructor <;> nlinarith [Nat.zero_le (q * count b t (j t)), Nat.zero_le (A * count b t (j t))]

theorem orbit_pool_budget_time {b d : ℕ} {j : ℕ → ℕ} {c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hj : ∀ᶠ t in atTop, j t < d)
    (pool : ℕ → Finset ℕ)
    (hs : ∀ᶠ t in atTop, c * (window b t (j t) : ℝ) / Real.log (window b t (j t)) ≤
      (pool t).card) (q A : ℕ) :
    ∀ᶠ t in atTop, 2 * (q + t * A) ≤ (pool t).card ∧
      16 * count b t (j t) ≤ (pool t).card := by
  filter_upwards [orbit_pool_budget hb hc hj pool hs q A, eventually_ge_atTop 1] with t h ht
  have hle : t ≤ count b t (j t) := by
    simpa [count] using Nat.pow_le_pow_right ht (show 1 ≤ step b (j t) from step_pos hb _)
  exact ⟨(Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_right A hle) q)).trans h.1,
    h.2⟩

end Q484.Scales
