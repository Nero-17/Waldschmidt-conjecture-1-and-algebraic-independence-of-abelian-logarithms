import Mathlib
open Filter Topology
namespace Q484.PackSeven

theorem finite_distance_iff {ι : Type*} [Fintype ι]
    (d : ℕ → ι → ℝ) (D : ℕ → ℝ)
    (c C : ℝ) (hc : 0 < c)
    (hd : ∀ n i, 0 ≤ d n i) (hD : ∀ n, 0 ≤ D n)
    (hlower : ∀ n, ∃ i, c * D n ≤ d n i)
    (hupper : ∀ n i, d n i ≤ C * D n) :
    (∀ i, Tendsto (fun n => d n i) atTop (𝓝 0)) ↔ Tendsto D atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n => ha.trans_le (hD n))
    · intro ε hε
      have hall : ∀ᶠ n in atTop, ∀ i, d n i < c * ε := by
        apply eventually_all.mpr
        intro i
        exact (h i).eventually (gt_mem_nhds (mul_pos hc hε))
      filter_upwards [hall] with n hn
      obtain ⟨i, hi⟩ := hlower n
      exact (mul_lt_mul_iff_right₀ hc).mp (hi.trans_lt (hn i))
  · intro h i
    have ht : Tendsto (fun n => C * D n) atTop (𝓝 0) := by
      simpa only [mul_zero] using h.const_mul C
    exact squeeze_zero (fun n => hd n i) (fun n => hupper n i) ht

end Q484.PackSeven
