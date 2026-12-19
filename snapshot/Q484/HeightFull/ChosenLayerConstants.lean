import Q484.Scales.LogScale

namespace Q484.HeightGrid
open Q484.Scales Filter

theorem chosen_constants_eventually {ι : Type*} {f : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m f atTop) (H δ : ℝ) (p s : ℕ) :
    ∀ᶠ j in f, 1 ≤ m j ∧ 5 ≤ smoothR (m j) ∧ H ≤ (2:ℝ)^smoothR (m j) ∧
      δ⁻¹ ≤ (2:ℝ)^smoothR (m j) ∧ (p:ℝ) ≤ (2:ℝ)^smoothR (m j) ∧
      (s:ℝ) ≤ smoothR (m j)^64 := by
  have top := smooth_top.comp hm
  have dyadic (x : ℝ) : ∀ᶠ j in f, x ≤ (2:ℝ)^smoothR (m j) := by
    filter_upwards [top.eventually (eventually_ge_atTop (Real.logb 2 (max 1 x)))] with j hj
    exact (le_max_right 1 x).trans ((Real.rpow_logb (by norm_num : (0:ℝ) < 2)
      (by norm_num) (by positivity : 0 < max 1 x)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hj))
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop 5), dyadic H, dyadic δ⁻¹, dyadic p,
    top.eventually (eventually_ge_atTop (s:ℝ))] with j hj hr hH hδ hp hs
  have h₁ : 1 ≤ smoothR (m j) := (by norm_num : (1:ℝ) ≤ 5).trans hr
  exact ⟨hj,hr,hH,hδ,hp,hs.trans (le_self_pow₀ h₁ (by decide))⟩

#print axioms chosen_constants_eventually
end Q484.HeightGrid
