import Q484.Scales.Paper

namespace Q484.PackSeven
open Filter Q484.Scales

/- N6Mean, TeX 854–861. At Q484.Projection.n6MeanActualApproximation
for arbitrary dimension g use Mc, ec for M and the radius, discharging
hm, he, growth and growM below. On the common tail rewrite both back to
the paper parameters (the same M as n6PaperSimultaneousThreshold).
The original chart, section, integral bounds and identification of the
chosen exponent p with the paper cutoff are still needed at that call. -/
theorem n6PaperMeanRadius {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (d p : ℕ) (hp : 1 ≤ p) (hd : p ≤ d + 1) :
    let R := fun j => smoothR (m j)
    let M := fun j => ⌈(m j : ℝ) * R j ^ (d + 1)⌉₊
    let e := fun j => (R j ^ p)⁻¹
    let Mc := fun j => max 1 (M j)
    let ec := fun j => ((max 1 (R j)) ^ p)⁻¹
    (∀ᶠ j in atTop, 1 ≤ M j ∧ 0 < e j ∧ 2 * e j ≤ 1) ∧
    Tendsto M atTop atTop ∧
    Tendsto (fun j => (M j : ℝ)) atTop atTop ∧
    Tendsto (fun j => (M j : ℝ) * e j) atTop atTop ∧
    (∀ j, 1 ≤ Mc j) ∧ (∀ j, 0 < ec j) ∧
    (∀ᶠ j in atTop, Mc j = M j ∧ ec j = e j) ∧
    Tendsto (fun j => (Mc j : ℝ) * ec j) atTop atTop ∧
    Tendsto (fun j => (Mc j : ℝ)) atTop atTop := by
  intro R M e Mc ec
  have topR : Tendsto R atTop atTop := smooth_top.comp scale.m_top
  have large : ∀ᶠ j in atTop, 1 ≤ R j := topR.eventually (eventually_ge_atTop 1)
  have lower (j : ℕ) : (m j : ℝ) * R j ^ (d + 1) ≤ (M j : ℝ) := Nat.le_ceil _
  have grow : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono' atTop _ scale.m_top
    filter_upwards [large] with j hj
    have h : (m j : ℝ) ≤ (M j : ℝ) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hj)).trans (lower j)
    exact_mod_cast h
  have growR : Tendsto (fun j => (M j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have prod : Tendsto (fun j => (M j : ℝ) * e j) atTop atTop := by
    have tm : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp scale.m_top
    apply tendsto_atTop_mono' atTop _ tm
    filter_upwards [large] with j hj
    change (m j : ℝ) ≤ (M j : ℝ) * (R j ^ p)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hj) p)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hd)
      (Nat.cast_nonneg (m j))).trans (lower j)
  have bigM : ∀ᶠ j in atTop, 1 ≤ M j := grow.eventually (eventually_ge_atTop 1)
  have same : ∀ᶠ j in atTop, Mc j = M j ∧ ec j = e j := by
    filter_upwards [large, bigM] with j hj hM
    exact ⟨max_eq_right hM, by simp only [ec, e, max_eq_right hj]⟩
  refine ⟨?_, grow, growR, prod, fun j => le_max_left _ _, ?_, same,
    prod.congr' ?_, growR.congr' ?_⟩
  · filter_upwards [bigM, large, topR.eventually (eventually_ge_atTop 2)] with j hM hj ht
    have hpos := pow_pos (zero_lt_one.trans_le hj) p
    refine ⟨hM, inv_pos.mpr hpos, ?_⟩
    change (2 : ℝ) * (R j ^ p)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
    exact le_trans ht (by simpa only [pow_one] using pow_le_pow_right₀ hj hp)
  · intro j
    exact inv_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (R j))) p)
  · filter_upwards [same] with j hj
    change (M j : ℝ) * e j = (Mc j : ℝ) * ec j
    rw [hj.1, hj.2]
  · filter_upwards [same] with j hj
    exact congrArg (fun n : ℕ => (n : ℝ)) hj.1.symm

#print axioms n6PaperMeanRadius
end Q484.PackSeven
