import Q484.Quant.Budget
import Q484.QuantFull.SideLimit

namespace Q484.Unnumbered
open Filter Topology

theorem second_scale (u : ℕ) (lower : ℝ) :
    ∃ A : ℝ, lower ≤ A ∧ 1 ≤ A ∧ 4*(u:ℝ) ≤ A*(Real.log 2/40) := by
  have hp : 0 < Real.log 2 / 40 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  exact ⟨max (max lower 1) (4*(u:ℝ)/(Real.log 2/40)),
    (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), (div_le_iff₀ hp).mp (le_max_right _ _)⟩

/-- The dimension and maximizing index can both vary with the layer data. -/
theorem second_common {D y row H : ℕ → ℝ} {A q C : ℝ} {u : ℕ}
    (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hq : 0 ≤ q) (hd : Tendsto D atTop atTop) (hy : Tendsto y atTop atTop)
    (hr : Tendsto (fun n => row n / Real.log (D n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => Real.log (D n) / y n) atTop (𝓝 0))
    (hh : ∀ᶠ n in atTop, A * Real.log (H n) ≤ y n) :
    ∀ᶠ n in atTop, ∀ w : ℕ, w ≤ u → ∀ length : Fin w → ℝ,
      (∀ i, 1 ≤ length i) →
      Real.log (∏ i, length i) ≤ C*(1+row n) + Real.log (H n) →
      ∀ j : Fin w, (⌈D n⌉₊ : ℝ)^q * length j ^ w ≤ Real.exp ((Real.log 2/40)*y n) := by
  have bound := Q484.Quant.side_limit (h := fun n => Real.log (H n))
    C C hA (Nat.cast_nonneg u) hsize hq (show q < q+1 by linarith) hd hy hr hs hh
  filter_upwards [bound, hd.eventually (eventually_gt_atTop 0)] with n hb hn
  intro w hw length hone hprod j
  have hp : 0 < (⌈D n⌉₊ : ℝ) := hn.trans_le (Nat.le_ceil _)
  have hlen := zero_lt_one.trans_le (hone j)
  apply Q484.Quant.budget_of_log hp (pow_pos hlen w) (Real.exp_pos _)
  rw [Real.log_exp]
  have hnonneg : 0 ≤ Real.log (∏ i, length i) :=
    by
      rw [Real.log_prod (fun i _ => (zero_lt_one.trans_le (hone i)).ne')]
      exact Finset.sum_nonneg (fun i _ => Real.log_nonneg (hone i))
  apply le_trans _ hb.2
  exact add_le_add le_rfl ((Q484.Quant.common_side_log length hone j).trans
    (mul_le_mul (Nat.cast_le.mpr hw) hprod hnonneg (Nat.cast_nonneg _)))

#print axioms second_scale
#print axioms second_common
end Q484.Unnumbered


