import JPackSevenUltra
namespace Q484.PackSeven

theorem closed_ball_series {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {n : ℕ} (b : (Fin n → ℕ) → K) (z : Fin n → K) (r B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ m, ‖b m‖ * r ^ (∑ i, m i) ≤ B * (1/2 : ℝ) ^ (∑ i, m i))
    (hz : ‖z‖ ≤ r) (hs : Summable (fun m => ‖b m * ∏ i, z i ^ m i‖)) :
    ‖∑' m, b m * ∏ i, z i ^ m i‖ ≤ B ∧
    ∀ J : ℕ, ‖(∑' m, b m * ∏ i, z i ^ m i) -
        ∑ m ∈ powerBox n J, b m * ∏ i, z i ^ m i‖ ≤ B * (1 / 2 : ℝ)^J := by
  constructor
  · suffices h : ∀ m, ‖b m * ∏ i, z i ^ m i‖ ≤ B by
      simpa only [Finset.sum_empty, sub_zero] using
        ultra_tail (fun m => b m * ∏ i, z i ^ m i) hs.of_norm ∅ B hB (fun m _ => h m)
    intro m
    have hp : (∏ i, ‖z i‖ ^ m i) ≤ r ^ (∑ i, m i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      have hr : 0 ≤ r := (norm_nonneg _).trans hz
      suffices h : ∀ s : Finset (Fin n), (∏ i ∈ s, ‖z i‖ ^ m i) ≤ ∏ i ∈ s, r ^ m i from
        h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz) _)
          ih (Finset.prod_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _)) (pow_nonneg hr _)
    simp only [norm_mul, norm_prod, norm_pow]
    refine (mul_le_mul_of_nonneg_left hp (norm_nonneg (b m))).trans ?_
    exact (hb m).trans (mul_le_of_le_one_right hB (pow_le_one₀ (by norm_num) (by norm_num)))
  · intro J
    refine power_box_tail J b z (r*2) B hB ?_ (by simpa using hz) hs
    intro m
    rw [mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hb m) (by positivity : 0 ≤ (2 : ℝ)^(∑ i, m i))).trans ?_
    rw [mul_assoc, ← mul_pow]
    norm_num

end Q484.PackSeven
