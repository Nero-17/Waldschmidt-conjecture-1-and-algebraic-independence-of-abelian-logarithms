import Q484.Unnumbered.AppBPriceFirstN6

namespace Q484.Unnumbered
open Filter Asymptotics

theorem appBTimeCapLittleN6 {ι : Type} {l : Filter ι} (h e E m : ι → ℕ)
    (hh : Tendsto h l atTop)
    (he : (fun i => (e i : ℝ)) =O[l] (fun i => (E i : ℝ)))
    (cap : ∀ᶠ i in l, m i * h i ≤ e i) :
    (fun i => (m i : ℝ)) =o[l] (fun i => (E i : ℝ)) := by
  obtain ⟨C,hC⟩ := he.bound
  have ht : Tendsto (fun i => (h i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hh
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [cap,hC,ht.eventually (eventually_ge_atTop (C/ε)),
    ht.eventually (eventually_gt_atTop 0)] with i hc hb hl hp
  change 0 < (h i : ℝ) at hp
  change C / ε ≤ (h i : ℝ) at hl
  change ‖(e i : ℝ)‖ ≤ C * ‖(E i : ℝ)‖ at hb
  change ‖(m i : ℝ)‖ ≤ ε * ‖(E i : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)] at hb ⊢
  apply le_of_mul_le_mul_right _ hp
  calc
    (m i : ℝ) * h i ≤ (e i : ℝ) := by exact_mod_cast hc
    _ ≤ C * E i := hb
    _ ≤ ((h i : ℝ) * ε) * E i :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hl) (by positivity)
    _ = ε * E i * h i := by ring

theorem appBTimeFloorN6 {ι : Type} {l : Filter ι} (h e E m : ι → ℕ)
    {K' c : ℕ} (gap : 20*c < K') (hh : Tendsto h l atTop)
    (he : (fun i => (e i : ℝ)) =O[l] (fun i => (E i : ℝ)))
    (floor : ∀ᶠ i in l, m i = e i * h i ^ (20*c) / h i ^ K') :
    (fun i => (m i : ℝ)) =o[l] (fun i => (E i : ℝ)) := by
  apply appBTimeCapLittleN6 h e E m hh he
  filter_upwards [floor,hh.eventually (eventually_ge_atTop 1)] with i hf hi
  have hp : 0 < h i := hi
  apply le_of_mul_le_mul_right _ (show 0 < h i ^ (20*c) by positivity)
  rw [mul_assoc, ← pow_succ']
  refine (Nat.mul_le_mul_left (m i) (pow_le_pow_right₀ hi gap)).trans ?_
  rw [hf]
  exact Nat.div_mul_le_self _ _

#print axioms appBTimeFloorN6
end Q484.Unnumbered
