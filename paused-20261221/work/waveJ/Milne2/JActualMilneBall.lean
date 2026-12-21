import JActualMilneChartMean
namespace Q484.PositiveSection
open Filter Topology

theorem milneBallInterior {X : Type*} [PseudoMetricSpace X] (F : X → ℝ)
    {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hlip : ∀ x y, |F x - F y| ≤ L * dist x y)
    {b : ℕ} {R : ℕ → ℝ} {M : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hM : Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop) :
    ∀ᶠ j in atTop, 0 < (M j : ℝ) ∧ ∀ x : X,
      4 * (R j ^ b)⁻¹ ≤ F x → ∀ y ∈ Metric.ball x (ρ / (M j : ℝ)),
        2 * (R j ^ b)⁻¹ ≤ F y := by
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ)),
    hM.eventually (eventually_gt_atTop (L * ρ / 2))] with j hRj hMj
  change L * ρ / 2 < (M j : ℝ) * (R j ^ b)⁻¹ at hMj
  have hη : 0 < (R j ^ b)⁻¹ := inv_pos.mpr (pow_pos hRj b)
  have hp : 0 < (M j : ℝ) * (R j ^ b)⁻¹ := lt_of_le_of_lt (by positivity) hMj
  have hm := pos_of_mul_pos_left hp hη.le
  have hscale : L * (ρ / (M j : ℝ)) ≤ 2 * (R j ^ b)⁻¹ := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    nlinarith only [hMj]
  refine ⟨hm,?_⟩
  intro x hx y hy
  have hd : dist y x < ρ / (M j : ℝ) := Metric.mem_ball.mp hy
  have hdiff : F x - F y ≤ 2 * (R j ^ b)⁻¹ := by
    calc
      _ ≤ |F x - F y| := le_abs_self _
      _ ≤ L * dist x y := hlip x y
      _ = L * dist y x := by rw [dist_comm x y]
      _ ≤ L * (ρ / (M j : ℝ)) := mul_le_mul_of_nonneg_left hd.le hL
      _ ≤ _ := hscale
  linarith only [hx,hdiff]

theorem milneMetricWeight {X : Type*} [PseudoMetricSpace X] (F : X → ℝ)
    {K ρ M : ℝ} (hK : 0 ≤ K) (hM : 0 < M)
    (hlip : ∀ x y, |F x - F y| ≤ K * dist x y)
    {x y : X} (hy : y ∈ Metric.ball x (ρ / M)) :
    Real.exp (M * F y) ≤ Real.exp (K * ρ) * Real.exp (M * F x) := by
  have hd := (lt_div_iff₀ hM).mp (Metric.mem_ball.mp hy)
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hlip y x)) hM.le
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [hh,mul_le_mul_of_nonneg_left hd.le hK]

end Q484.PositiveSection
