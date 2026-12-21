import Q484.Unnumbered20.FWScaleNext

open Filter

namespace Q484.JU27Margin

theorem margin_bound {e : ℕ} {idx cov B : ℝ} (he : e ≤ 9) (hb : 0 < B)
    (hi : idx ≤ cov) (hh : cov ≤ 3 ^ e * B ^ e) :
    idx / B ^ e ≤ (3 : ℝ) ^ 9 := by
  apply (div_le_iff₀ (pow_pos hb e)).mpr
  exact (hi.trans hh).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) he)
      (pow_pos hb e).le)

theorem no_diverging_margin {ι : Type*} {l : Filter ι} [l.NeBot]
    {e : ι → ℕ} {idx cov B : ι → ℝ}
    (he : ∀ᶠ i in l, e i ≤ 9) (hb : ∀ᶠ i in l, 0 < B i)
    (hi : ∀ᶠ i in l, idx i ≤ cov i)
    (hh : ∀ᶠ i in l, cov i ≤ 3 ^ e i * B i ^ e i) :
    ¬ Tendsto (fun i => idx i / B i ^ e i) l atTop := by
  intro h
  have hbound : ∀ᶠ i in l, idx i / B i ^ e i ≤ (3 : ℝ) ^ 9 := by
    filter_upwards [he, hb, hi, hh] with i hn hp hu hv
    exact margin_bound hn hp hu hv
  obtain ⟨_, hu, hv⟩ := (hbound.and (h.eventually (eventually_gt_atTop ((3 : ℝ) ^ 9)))).exists
  exact (not_lt_of_ge hu) hv

theorem eventually_nontrivial {ι : Type*} {l : Filter ι}
    {e d : ι → ℕ} {idx cov B : ι → ℝ}
    (he : ∀ᶠ i in l, e i ≤ 9) (hb : ∀ᶠ i in l, 0 < B i)
    (hd : ∀ᶠ i in l, 0 < d i)
    (hi : ∀ᶠ i in l, d i = 1 → idx i ≤ cov i)
    (hh : ∀ᶠ i in l, cov i ≤ 3 ^ e i * B i ^ e i)
    (h : Tendsto (fun i => idx i / B i ^ e i) l atTop) :
    ∀ᶠ i in l, 1 < d i := by
  filter_upwards [he, hb, hd, hi, hh, h.eventually (eventually_gt_atTop ((3 : ℝ) ^ 9))]
    with i hn hp hd' hu hv hw
  by_contra hle
  have hone : d i = 1 := by omega
  exact (not_lt_of_ge (margin_bound hn hp (hu hone) hv)) hw

end Q484.JU27Margin
