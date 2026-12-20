import Q484.Unnumbered.Common
import Q484.Unnumbered.Second

open Filter Asymptotics Topology
namespace Q484.Unnumbered

theorem common_uniform {D y row H volume : ℕ → ℝ} {A q C B : ℝ} {u : ℕ}
    (hB : 0 < B) (hv : (fun n => Real.log (volume n)) =o[atTop] (fun n => Real.log (D n)))
    (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hq : 0 ≤ q) (hd : Tendsto D atTop atTop) (hy : Tendsto y atTop atTop)
    (hr : Tendsto (fun n => row n / Real.log (D n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => Real.log (D n) / y n) atTop (𝓝 0))
    (hh : ∀ᶠ n in atTop, A * Real.log (H n) ≤ y n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : ℕ, w ≤ u → ∀ length : Fin w → ℝ,
      (∀ i, 1 ≤ length i) → ∀ j : Fin w,
      (∏ i, length i ≤ B * volume n →
        ‖Real.log (length j ^ w)‖ ≤ ε * ‖Real.log (D n)‖) ∧
      (Real.log (∏ i, length i) ≤ C*(1+row n) + Real.log (H n) →
        (⌈D n⌉₊ : ℝ)^q * length j ^ w ≤ Real.exp ((Real.log 2/40)*y n)) := by
  have hc : (fun _ : ℕ => Real.log B) =o[atTop] (fun n => Real.log (D n)) :=
    isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono
      (fun n => Real.le_norm_self (Real.log (D n))) (Real.tendsto_log_atTop.comp hd)))
  have hb := (hc.add hv).const_mul_left (u : ℝ)
  filter_upwards [hb.bound he, second_common (C := C) hA hsize hq hd hy hr hs hh]
    with n hfirst hsecond
  intro w hw length hone j
  refine ⟨?_, fun hp => hsecond w hw length hone hp j⟩
  intro hp
  have hlen := common_length_bound hone hp j
  have hm := (hone j).trans hlen
  have hn : volume n ≠ 0 := fun h => by rw [h, mul_zero] at hm; exact (not_le.mpr zero_lt_one) hm
  refine le_trans ?_ hfirst
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (Real.log_nonneg (one_le_pow₀ (hone j))), Real.log_pow]
  apply le_trans _ (le_abs_self _)
  rw [← Real.log_mul hB.ne' hn]
  exact mul_le_mul (Nat.cast_le.mpr hw)
    (Real.log_le_log (zero_lt_one.trans_le (hone j)) hlen)
    (Real.log_nonneg (hone j)) (Nat.cast_nonneg _)

#print axioms common_uniform
end Q484.Unnumbered
