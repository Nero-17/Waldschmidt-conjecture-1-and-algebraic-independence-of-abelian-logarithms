import Q484.Height.MarkedChoice
import Q484.Scales.Base
import Q484.Stopping.RankTransfer

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem scaled_marked_rank (r d : ℕ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b)
    {j : ℕ → ℕ} (stop : ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t)) :
    ∀ᶠ t in atTop,
      let F := stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
        (cutoff b t) (stageError d (level b d t)) (j t)
      0 < Module.finrank ℤ (integralSolutions F) ∧ Module.finrank ℤ (integralSolutions F) ≤ d := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.mpr hw) (2*r))
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  have top := level_top b d
  filter_upwards [stop, eventually_ge_atTop 1, top.eventually (eventually_ge_atTop N),
    top.eventually (eventually_ge_atTop 4), top.eventually (eventually_ge_atTop d),
    top.eventually (eventually_ge_atTop (d*d.factorial))] with t hs ht hn hn4 hnd hnf
  intro F
  have hj : j t < d := hs.1
  let n := level b d t
  let m := stageSize d n (j t)
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hn4
  have hge : n ≤ m := stageSize_ge d n (j t) hn1
  have hR := Nat.pow_le_pow_right (n := 2) (by decide) hge
  have budget := stage_budget d (2^n) m (hnd.trans hge) (hn4.trans hge)
    ((hnf.trans (Nat.lt_two_pow_self (n := n)).le).trans hR) hR
  obtain ⟨v,hv,err⟩ := pure_stage_distance (2*r) w (cutoff b t) (stageError d n) (j t)
    (2^n) (((2:ℝ)^(m^10))⁻¹) (one_le_pow₀ (by decide)) (by
      intro i hi
      simpa [n] using cutoff_le hb ht (hi.trans hj).le) (by positivity) (by
      intro i hi
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.pow_le_pow_left (stageSize_anti d n hn1 (Nat.succ_le_of_lt hi)) _)
  have close : ‖pureCoordinates (2*r) w - v‖ ≤ ((2:ℝ)^(m^5))⁻¹ := by
    refine le_trans err ?_
    simpa only [hd] using budget
  have small : ((2:ℝ)^(m^5))⁻¹ < ‖w .scalar‖^(2*r) := by
    refine lt_of_le_of_lt ?_ hN
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    exact (hn.trans hge).trans (by
      simpa using Nat.pow_le_pow_right (hn1.trans hge) (show 1 ≤ 5 by decide))
  rw [← rational_equation_rank, ← equation_rank_transfer]
  constructor
  · apply Module.finrank_pos_iff.mpr
    refine ⟨⟨⟨v,hv⟩,0,?_⟩⟩
    intro h
    have hz : v = 0 := congrArg Subtype.val h
    rw [hz,sub_zero] at close
    exact (pure_stage_first (2*r) w .scalar).not_gt (close.trans_lt small)
  · refine (equationSpace ℂ F).finrank_le.trans ?_
    simpa using hd.ge

end Q484.Signed
