import Mathlib

namespace Q484.Main
open Filter Topology

/-- A prescribed divisibility constraint may be imposed before shrinking.
The integer multiplier is arbitrary, even after the common power is fixed. -/
theorem sampling_common_multiple_radius
    {K ι : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    (p d : ℕ) (hp : 0 < p) (hd : 0 < d) (hsmall : ‖(p : K)‖ < 1)
    (v : ι → K) (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ d ∣ n₀ ∧
      ∀ (i : ι) (a : ℤ), ‖(a : K) * ((n₀ : K) * v i)‖ < radius i := by
  have hnat : ∀ a : ℕ, ‖(a : K)‖ ≤ 1 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ih (by simp))
  have hint : ∀ a : ℤ, ‖(a : K)‖ ≤ 1 := by
    intro a
    cases a with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [Int.cast_negSucc, norm_neg]
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hnat (n + 1)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : K)) hsmall
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i : ι,
      ‖(p : K)‖ ^ k * ‖(d : K) * v i‖ < radius i := by
    apply eventually_all.mpr
    intro i
    exact (hlim.mul_const ‖(d : K) * v i‖).eventually
      (gt_mem_nhds (by simpa using hr i))
  obtain ⟨k,hk⟩ := hev.exists
  refine ⟨d * p ^ k, Nat.mul_pos hd (pow_pos hp _), dvd_mul_right _ _, ?_⟩
  intro i a
  rw [norm_mul, Nat.cast_mul, Nat.cast_pow, mul_comm (d : K), mul_assoc,
    norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hint a)) (hk i)

end Q484.Main
