import Q484.Unnumbered.AppBPriceFirstN6
namespace Q484.Unnumbered
open Real Filter Asymptotics

theorem appBPriceScaleN6 {ι : Type} {l : Filter ι} {h E : ι → ℕ}
    (hh : Tendsto h l atTop) {r : ι → ℝ}
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i)) :
    Tendsto E l atTop := by
  have top : Tendsto (fun i => (h i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hh
  have expTop : Tendsto (fun i => (h i : ℝ) + r i) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [top.eventually (eventually_ge_atTop (2*b)),
      hr.def (by norm_num : (0 : ℝ) < 1 / 2)] with i hi small
    simp only [Real.norm_eq_abs, Nat.abs_cast] at small
    linarith [(abs_le.mp small).1]
  have big := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1:ℝ) < 2)).comp expTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [he, big.eventually (eventually_ge_atTop (b : ℝ))] with i eq ge
  change (b : ℝ) ≤ (2 : ℝ) ^ ((h i : ℝ) + r i) at ge
  rw [← eq] at ge
  exact_mod_cast ge

theorem appBPriceLambdaN6 {ι : Type} {l : Filter ι} {E lam : ι → ℕ}
    (hE : Tendsto E l atTop) {δ Δ σ R : ℝ} (hΔ : 0 < Δ) (hσ : 0 ≤ σ)
    (small : Δ * σ * R < δ / 4) {e : ι → ℕ}
    (ratio : ∀ᶠ i in l, (e i : ℝ) ≤ R * E i)
    (cap : ∀ᶠ i in l, (lam i : ℝ) ≤ σ * e i) :
    ∀ᶠ i in l, Δ * lam i < δ * E i / 4 := by
  filter_upwards [hE.eventually (eventually_gt_atTop 0), ratio, cap] with i hi hr hc
  have hp : 0 < (E i : ℝ) := by exact_mod_cast hi
  calc
    _ ≤ Δ * (σ * (R * E i)) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hr hσ)) hΔ.le
    _ = Δ * σ * R * E i := by ring
    _ < δ / 4 * E i := mul_lt_mul_of_pos_right small hp
    _ = _ := by ring

#print axioms appBPriceScaleN6
#print axioms appBPriceLambdaN6
end Q484.Unnumbered
