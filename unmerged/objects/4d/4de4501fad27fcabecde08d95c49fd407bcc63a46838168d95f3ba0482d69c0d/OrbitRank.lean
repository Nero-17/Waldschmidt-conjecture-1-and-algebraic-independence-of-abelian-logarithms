import Q484.Stopping.ComplexRank

namespace Q484.Height
open Q484.Main Q484.Stopping Filter Module

theorem orbit_rank {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) {d : ℕ} (hd : d = Fintype.card κ)
    (F : ℕ → Set (κ → ℤ)) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (close : ∀ᶠ t in atTop, Metric.infDist h (equationSpace ℂ (F t) : Set _) ≤
      ((2:ℝ)^((N t)^5))⁻¹) :
    ∀ᶠ t in atTop, 0 < Module.finrank ℤ (integralSolutions (F t)) ∧
      Module.finrank ℤ (integralSolutions (F t)) ≤ d := by
  have hne : h ≠ 0 := fun hz => he (congrFun hz e)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hne)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hn
  filter_upwards [close, hN.eventually (eventually_ge_atTop n)] with t hc ht
  have hpow : n ≤ (N t)^5 := ht.trans (Nat.le_self_pow (by decide) _)
  have small : ((2:ℝ)^((N t)^5))⁻¹ < ‖h‖ :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hpow)).trans_lt hn
  obtain ⟨z, hz, hnear⟩ :=
    (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ (F t)).zero_mem⟩).mp (hc.trans_lt small)
  have hnz : z ≠ 0 := by
    intro hz0
    rw [hz0, dist_zero_right] at hnear
    exact (lt_irrefl _) hnear
  haveI : Nontrivial (equationSpace ℂ (F t)) :=
    ⟨⟨⟨z,hz⟩, 0, fun heq => hnz (congrArg Subtype.val heq)⟩⟩
  refine ⟨lt_of_lt_of_le (Module.finrank_pos) (complex_rank_le_integral (F t)), ?_⟩
  rw [hd]
  simpa using (integralSolutions (F t)).finrank_le

end Q484.Height
