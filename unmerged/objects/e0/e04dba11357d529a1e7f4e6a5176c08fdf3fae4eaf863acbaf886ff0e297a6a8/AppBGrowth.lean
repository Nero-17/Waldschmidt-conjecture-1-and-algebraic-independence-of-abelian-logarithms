import Q484.Unnumbered.AppBSequence

namespace Q484.Unnumbered
open Real Filter Topology Asymptotics

/-- ATG p.74. Absorb the constant in the denominator exponent by increasing
the polynomial degree once. -/
theorem appB_growth {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (C : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (C * (h i : ℝ)^k)) :
    Tendsto (fun i => log (E i : ℝ) / h i) l (𝓝 (log 2)) ∧
    ∀ᶠ i in l, (B i : ℝ) / E i ≤ (h i : ℝ)^(k+1) := by
  have ht : Tendsto (fun i => (h i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hh
  have hp := ht.eventually (eventually_gt_atTop 0)
  constructor
  · have hz : Tendsto (fun i => r i / (h i : ℝ)) l (𝓝 0) := hr.tendsto_div_nhds_zero
    have ha := (hz.const_add 1).mul_const (log 2)
    rw [add_zero, one_mul] at ha
    refine ha.congr' ?_
    filter_upwards [hp, he] with i hi hiE
    change 0 < (h i : ℝ) at hi
    rw [hiE, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    field_simp
  · filter_upwards [he, hb, ht.eventually (eventually_ge_atTop C)] with i hiE hi hiC
    have pos : 0 < (E i : ℝ) := hiE.symm ▸ Real.rpow_pos_of_pos (by norm_num) _
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm _ (E i : ℝ), pow_succ']
    exact hi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hiC (by positivity)) pos.le)

#print axioms appB_growth
end Q484.Unnumbered
