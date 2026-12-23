import Q484.Quant.WindowProduct
namespace Q484.Quant
open Filter Finset Q484.Main
set_option maxHeartbeats 1500000

theorem n13_budget (a : ℝ) (ha : 0 < a) :
    ∀ᶠ y : ℝ in atTop,
      let P := (Finset.Icc ⌈y⌉₊ ⌊2*y⌋₊).filter Nat.Prime
      let Λ := ((∏ p ∈ P, p : ℕ) : ℝ)
      let t := ⌈y ^ (a/4)⌉₊
      let D := y ^ t
      0 < Λ ∧ Real.log 2 / 40 * y ≤ Real.log Λ ∧ Real.log Λ ≤ 4 * y * Real.log 4 ∧
      0 < t ∧ Real.log D = (t : ℝ) * Real.log y ∧
      y ^ (a/4) * Real.log y ≤ Real.log D ∧
      Real.log D ≤ 2 * y ^ (a/4) * Real.log y := by
  filter_upwards [real_prime_window, window_product, eventually_ge_atTop (2:ℝ)] with y hw hp hy
  intro P Λ t D
  have hy1 : 1 < y := by linarith
  have hy0 := zero_lt_one.trans hy1
  have hsub : primeWindowSet ⌊y⌋₊ ⊆ P := by
    intro p h
    obtain ⟨h1,h2,h3⟩ := hw.2.2 p h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr h1.le,Nat.le_floor h2⟩,h3⟩
  have hle : ((∏ p ∈ primeWindowSet ⌊y⌋₊, p : ℕ) : ℝ) ≤ Λ :=
    Nat.cast_le.mpr (Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p h _ => (mem_filter.mp h).2.one_lt.le))
  have hc := Nat.le_ceil y
  have hc2 : 2 ≤ ⌈y⌉₊ := by exact_mod_cast hy.trans hc
  have bound := (Q484.Scales.log_prime_product_bounds (P := P) hc2
    (fun p h => by
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp h).1
      refine ⟨h1,h2.trans (Nat.floor_le_of_le ?_)⟩
      push_cast
      exact mul_le_mul_of_nonneg_left hc (by norm_num))
    (fun p h => (mem_filter.mp h).2)).2
  have hpow : 1 ≤ y ^ (a/4) := Real.one_le_rpow hy1.le (by positivity)
  have hlog : Real.log D = (t : ℝ) * Real.log y := by unfold D; rw [Real.log_pow]
  refine ⟨hp.1.trans_le hle,hp.2.1.trans (Real.log_le_log hp.1 hle),bound.trans ?_,
    Nat.ceil_pos.mpr (zero_lt_one.trans_le hpow),hlog,?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    linarith [Nat.ceil_lt_add_one hy0.le]
  · rw [hlog]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_pos hy1).le
  · rw [hlog]
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos hy1).le
    unfold t
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hpow)]
end Q484.Quant
