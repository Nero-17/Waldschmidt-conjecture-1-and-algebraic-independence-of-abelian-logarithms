import Q484.Scales.PrimeSet
import Q484.Scales.Height

namespace Q484.Signed
open Filter Q484.Scales

def scaledPool (b : ℕ) (j : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.Ioc (window b t (j t)) (2 * window b t (j t))).filter Nat.Prime

theorem scaled_pool {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ t in atTop, j t < d) :
    ∃ l : ℕ → ℕ,
      (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2 : ℤ) ^ l t) ∧
      (∀ q : ℕ, ∀ᶠ t in atTop, 2 * (q + l t * (d+1)) ≤ (scaledPool b j t).card) ∧
      (∀ᶠ t in atTop, (scaledPool b j t).Nonempty) := by
  have hc := eventually_prime_set hb hj (show (0 : ℝ) < 1 from one_pos) (scaledPool b j) (by
    filter_upwards with t
    refine ⟨fun p hp => ?_,fun p hp => (Finset.mem_filter.mp hp).2,by simp [scaledPool]⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact ⟨hl.le,hu⟩)
  have bound (q : ℕ) : ∀ᶠ t in atTop,
      2 * (q + prevBits b t (j t) * (d+1)) ≤ (scaledPool b j t).card := by
    filter_upwards [hc,eventually_ge_atTop q,eventually_ge_atTop (d+1)] with t h hq hd
    have ht : t ≤ count b t (j t) := by
      simpa only [pow_one, count] using
        Nat.pow_le_pow_right (show 1 ≤ t by omega) (show 1 ≤ step b (j t) from step_pos hb _)
    have hl : prevBits b t (j t) * (d+1) ≤ count b t (j t) :=
      (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self _ _)
    have := h.1
    omega
  refine ⟨fun t => prevBits b t (j t), ?_, bound, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with t ht
    intro i hi
    exact (previous_cutoff hb ht hi).trans_eq (by push_cast; rfl)
  · filter_upwards [bound 1] with t ht
    exact Finset.card_pos.mp (by omega)

end Q484.Signed
