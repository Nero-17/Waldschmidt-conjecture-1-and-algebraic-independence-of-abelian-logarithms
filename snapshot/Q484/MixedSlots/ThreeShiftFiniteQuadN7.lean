import Mathlib

namespace Q484.MixedSlots
open Filter Finset
open scoped Topology

theorem threeShiftFiniteQuadN7 {K : Type} [NormedField K] [IsUltrametricDist K]
    (N : ℕ) (F : PowerSeries K) (x y : K)
    (hzero : PowerSeries.coeff 0 F = 0)
    (hlinear : PowerSeries.coeff 1 F = (N : K))
    (hint : ∀ n : ℕ, 2 ≤ n → ‖PowerSeries.coeff n F‖ ≤ 1)
    (hx : ‖x‖ ≤ 1)
    (eval : HasSum (fun n : ℕ => PowerSeries.coeff n F * x ^ n) y) :
    ‖y - (N : K) * x‖ ≤ ‖x‖ ^ 2 := by
  let f := fun n : ℕ => PowerSeries.coeff n F * x ^ n
  have ht : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, f n) atTop (𝓝 y) := eval
  have bound (s : Finset ℕ) (hs : 1 ∉ s) : ‖∑ n ∈ s, f n‖ ≤ ‖x‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp [sq_nonneg]
    | @insert n s hn ih =>
      rw [Finset.sum_insert hn]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (ih ?_))
      · by_cases h : n = 0
        · subst n
          simp [f, hzero, sq_nonneg]
        have ne : n ≠ 1 := fun e => hs (by simp [e])
        have htwo : 2 ≤ n := by omega
        unfold f
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hint n htwo)).trans
          (pow_le_pow_of_le_one (norm_nonneg _) hx htwo)
      · exact fun h => hs (Finset.mem_insert_of_mem h)
  apply le_of_tendsto (ht.sub_const ((N : K) * x)).norm
  filter_upwards [eventually_ge_atTop ({1} : Finset ℕ)] with s hs
  have h1 : 1 ∈ s := hs (by simp)
  change ‖(∑ n ∈ s, f n) - (N : K) * x‖ ≤ ‖x‖ ^ 2
  have hf : f 1 = (N : K) * x := by simp [f, hlinear]
  rw [← hf, ← Finset.sum_erase_eq_sub h1]
  exact bound _ (Finset.notMem_erase _ _)

#print axioms threeShiftFiniteQuadN7
end Q484.MixedSlots
