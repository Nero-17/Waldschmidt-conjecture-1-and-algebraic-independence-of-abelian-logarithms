import Q484.Unnumbered.AppBExec00Price
namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral Q484.Perimeter

theorem u31_growth {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ) {P : ι → Prop} (hp : ∃ᶠ i in l, P i) :
    (fun i => 2 + 2 * (log (1 + (B i:ℝ)/E i) / log 2)) =o[l] (fun i => (E i:ℝ)) ∧
    ∃ᶠ i in l, P i ∧ 2 + 2 * (log (1 + (B i:ℝ)/E i) / log 2) < δ * E i := by
  obtain ⟨growth,poly⟩ := appB_growth h E B hh r hr he k K hb
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ i in l,
      2 + 2 * (log (1 + (B i:ℝ)/E i) / log 2) < c * E i := by
    intro c hc
    filter_upwards [hh.eventually (detLossSmall (k+1) hc),
      growth_dominates h E hh growth, poly] with i bound hi hpoly
    exact bound (E i) (B i) hi hpoly
  constructor
  · apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [small c hc] with i hi
    have hl : 0 ≤ log (1 + (B i:ℝ)/E i) := log_nonneg (by
      exact le_add_of_nonneg_right (by positivity))
    have ht : 0 < log 2 := log_pos (by norm_num)
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 + 2 *
      (log (1 + (B i:ℝ)/E i) / log 2) by positivity), Nat.abs_cast]
    exact hi.le
  · exact hp.and_eventually (small δ hd)
end Q484.Unnumbered
