import JKDenHeight

namespace Q484.Main
open Finset
open scoped Classical

variable {K W T : Type} [Field K]

theorem log_ab_inv (v : K →*₀ ℝ) (d : K) :
    Real.log (v d⁻¹) = -Real.log (v d) := by
  rw [map_inv₀, Real.log_inv]

theorem log_ab_inv_prod (v : K →*₀ ℝ) (s : Finset T) (d : T → K)
    (hd : ∀ i ∈ s, d i ≠ 0) :
    (∏ i ∈ s, (d i)⁻¹) = (∏ i ∈ s, d i)⁻¹ ∧
    (∏ i ∈ s, (d i)⁻¹) ≠ 0 ∧
    v (∏ i ∈ s, (d i)⁻¹) ≠ 0 ∧
    Real.log (v (∏ i ∈ s, (d i)⁻¹)) = -Real.log (v (∏ i ∈ s, d i)) := by
  have hp : (∏ i ∈ s, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have he : (∏ i ∈ s, (d i)⁻¹) = (∏ i ∈ s, d i)⁻¹ := by
    rw [Finset.prod_inv_distrib]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he]
    exact inv_ne_zero hp
  · rw [he]
    exact (map_ne_zero v).mpr (inv_ne_zero hp)
  · rw [he]
    exact log_ab_inv v _

lemma negative_part_sum (places : Finset W) (weight f : W → ℝ)
    (h : ∑ w ∈ places, weight w * f w = 0) :
    (∑ w ∈ places, weight w * max 0 (-f w)) =
      ∑ w ∈ places, weight w * max 0 (f w) := by
  calc
    _ = ∑ w ∈ places, (weight w * max 0 (f w) - weight w * f w) := by
      refine Finset.sum_congr rfl ?_
      intro w _
      have hp : max 0 (-f w) = max 0 (f w) - f w := by
        rcases le_total (f w) 0 with hw | hw
        · rw [max_eq_left hw, max_eq_right (neg_nonneg.mpr hw), zero_sub]
        · rw [max_eq_right hw, max_eq_left (neg_nonpos.mpr hw), sub_self]
      rw [hp, mul_sub]
    _ = _ := by rw [Finset.sum_sub_distrib, h, sub_zero]

lemma inverse_log_height (places : Finset W) (weight : W → ℝ)
    (ab : W → K →*₀ ℝ) (d : K)
    (h : ∑ w ∈ places, weight w * Real.log (ab w d) = 0) :
    (∑ w ∈ places, weight w * max 0 (Real.log (ab w d⁻¹))) =
      ∑ w ∈ places, weight w * max 0 (Real.log (ab w d)) := by
  simp only [log_ab_inv]
  exact negative_part_sum places weight (fun w => Real.log (ab w d)) h

theorem subset_cost_eq (L g : ℕ) (C : ℝ) :
    (∑ _t : ↥((univ : Finset (Fin L)).powersetCard (g + 1)), C) =
      (L.choose (g + 1) : ℝ) * C := by
  simp [Finset.card_powersetCard, nsmul_eq_mul]

theorem subset_cost_le (L g : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∑ _t : ↥((univ : Finset (Fin L)).powersetCard (g + 1)), C) ≤
      (L : ℝ) ^ (g + 1) * C := by
  rw [subset_cost_eq]
  apply mul_le_mul_of_nonneg_right _ hC
  exact_mod_cast Nat.choose_le_pow L (g + 1)

-- Use the same sample and subset family as jv_shift_actual.
theorem shift_inverse_den_height {Row : Type} [Fintype W] (L g : ℕ)
    (den : (Fin L → Row) → Finset (Fin L) → K) (s : Fin L → Row)
    (hn : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1), den s t ≠ 0)
    (ab : W → K →*₀ ℝ) (weight : W → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (C : ℝ) (hC : 0 ≤ C)
    (pf : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      ∑ w, weight w * Real.log (ab w (den s t)) = 0)
    (each : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      (∑ w, weight w * max 0 (Real.log (ab w (den s t)))) ≤ C) :
    (∑ w, weight w * max 0 (Real.log (ab w
      (∏ t : ↥((univ : Finset (Fin L)).powersetCard (g+1)), (den s t.val)⁻¹)))) ≤
      (L.choose (g+1) : ℝ) * C ∧
    (L.choose (g+1) : ℝ) * C ≤ (L : ℝ) ^ (g+1) * C := by
  constructor
  · rw [← subset_cost_eq L g C]
    refine common_shift_den_height
      (fun (r : Fin L → Row) (t : ↥((univ : Finset (Fin L)).powersetCard (g+1))) =>
        (den r t.val)⁻¹) s (fun t => inv_ne_zero (hn t.val t.property))
      ab weight hw (fun _ => C) ?_
    intro t
    rw [inverse_log_height univ weight ab (den s t.val) (pf t.val t.property)]
    exact each t.val t.property
  · rw [← subset_cost_eq L g C]
    exact subset_cost_le L g C hC

end Q484.Main
