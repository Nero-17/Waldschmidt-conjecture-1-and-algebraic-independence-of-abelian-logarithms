import Q484.JointCrystal.ManyMoveCost
import Q484.JointCrystal.CurveTailScale
import Q484.CrystalFull.ManyRead

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Stopping Q484.Height Q484.General Q484.Scales Filter

theorem many_stage_start {σ : Type} [Fintype σ] [DecidableEq σ]
    {h : ℕ} {F : Frame ℂ} {U : σ → Frame ℂ} {e : Words σ h}
    {k p b d : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn h F U)
      (symmetryForms (Letter σ) (2*h)) k p b d r (j r) (q r) (P r)) :
    ∀ᶠ r in atTop,
      let G := stageSystem (pairColumn h F U) (symmetryForms (Letter σ) (2*h))
        d (level b d) (cutoff b) r (j r)
      let m := Q484.Main.sampledIndex G (P r) (q r)
      ∃ v ∈ equationSpace ℂ G, ‖pairColumn h F U-v‖ ≤ ((2 : ℝ)^((m/2)^5))⁻¹ := by
  filter_upwards [sel,eventually_ge_atTop 1] with r hs hr
  exact (selected_index_close hb hr hs).2.2

theorem many_move_cost_half (a b d t : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ m : ℕ in atTop,
      ((d : ℝ) * (C * (((m^a : ℕ) : ℝ) + 1)^5)^b)^t * ((2 : ℝ)^((m/2)^5))⁻¹ ≤
        ((2 : ℝ)^(2*m^4))⁻¹ := by
  let c := ((d : ℝ) * (C * 2^5)^b)^t
  have hc := (tendsto_pow_const_div_const_pow_of_one_lt (a*5*b*t)
    (by norm_num : (1 : ℝ) < 2)).const_mul c
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 729] with m hm hm3
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hb : ((m^a : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ)^a := by
    rw [Nat.cast_pow]
    linarith [one_le_pow₀ hm1 (n := a)]
  have hpoly : ((d : ℝ) * (C * (((m^a : ℕ) : ℝ) + 1)^5)^b)^t ≤ (2 : ℝ)^m := by
    calc
      _ ≤ ((d : ℝ) * (C * (2 * (m : ℝ)^a)^5)^b)^t := by gcongr
      _ = c * (m : ℝ)^(a*5*b*t) := by
        simp only [c,pow_mul,mul_pow]
        ring
      _ ≤ (2 : ℝ)^m := by
        change c * ((m : ℝ)^(a*5*b*t) / (2 : ℝ)^m) < 1 at hm
        rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hm
        exact hm.le
  have hr : m + 2*m^4 ≤ (m/2)^5 := by
    have h4 : m ≤ m^4 := by simpa using pow_le_pow_right₀ (by omega : 1 ≤ m) (by decide : 1 ≤ 4)
    calc
      _ ≤ m^4 * 3 := by omega
      _ ≤ (3*(m/2))^4 * 3 := by gcongr; omega
      _ = (m/2)^4 * 243 := by ring
      _ ≤ (m/2)^4 * (m/2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hr

end Q484.JointCrystal
