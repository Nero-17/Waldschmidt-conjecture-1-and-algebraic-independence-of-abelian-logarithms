import Q484.Unnumbered.AppBTimeFloorN6
namespace Q484.Unnumbered
open Filter Asymptotics
theorem appBPriceCompareN7 {ι : Type} {l : Filter ι}
    (T k p e E B h : ι → ℕ) (P c : ℕ)
    (he : ∀ i, e i = T i * P)
    (hE : ∀ i, E i = k i * p i * T i)
    (hkp : ∀ i, 0 < k i * p i)
    (hb : ∀ i, B i ≤ e i * h i ^ c) :
    ((fun i => (e i : ℝ)) =O[l] (fun i => (E i : ℝ))) ∧
      ∀ i, B i ≤ E i * (P * h i ^ c) := by
  have bound (i : ι) : e i ≤ E i * P := by
    rw [he i, hE i]
    apply Nat.mul_le_mul_right
    simpa only [one_mul] using Nat.mul_le_mul_right (T i) (show 1 ≤ k i * p i from hkp i)
  constructor
  · refine isBigO_iff.mpr ⟨(P : ℝ), Eventually.of_forall ?_⟩
    intro i
    change ‖(e i : ℝ)‖ ≤ (P : ℝ) * ‖(E i : ℝ)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact_mod_cast bound i
  · intro i
    rw [← mul_assoc]
    exact (hb i).trans (Nat.mul_le_mul_right _ (bound i))
#print axioms appBPriceCompareN7
theorem appBPadGrowthN7 {ι : Type} {l : Filter ι}
    (h e E : ι → ℕ) (A c K : ℕ) (hh : Tendsto h l atTop)
    (large : ∀ᶠ i in l, h i ^ (4 + K) ≤ E i)
    (ratio : ∀ᶠ i in l, E i ≤ A * e i) :
    ∀ᶠ i in l, h i ^ (3 + K) ≤ e i * h i ^ (10*c) := by
  filter_upwards [large, ratio, hh.eventually (eventually_ge_atTop A),
    hh.eventually (eventually_ge_atTop 1)] with i hl hr ha hi
  have step : h i ^ (3 + K) * h i ≤ e i * h i := by
    rw [← pow_succ, show 3 + K + 1 = 4 + K by omega, mul_comm (e i)]
    exact hl.trans (hr.trans (Nat.mul_le_mul_right _ ha))
  have le : h i ^ (3 + K) ≤ e i := le_of_mul_le_mul_right step hi
  exact le.trans (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < h i from hi) _))
#print axioms appBPadGrowthN7
end Q484.Unnumbered

