import Mathlib
open Filter Topology
namespace Q484.AddGauss
variable {K : Type*} [NormedField K] {n : ℕ}
theorem n7_gauss_monomial (a : K) (m : Fin n → ℕ) (z : Fin n → K)
    (r B : ℝ) (hr : 0 < r) (hz : ‖z‖ ≤ r) (hm : 2 ≤ ∑ k, m k)
    (ha : ‖a‖ * r ^ (∑ k, m k) ≤ B) :
    ‖a * ∏ k, z k ^ m k‖ ≤ B * (‖z‖ / r) ^ 2 := by
  have hq : 0 ≤ ‖z‖ / r := by positivity
  have hB : 0 ≤ B := (mul_nonneg (norm_nonneg a) (pow_nonneg hr.le _)).trans ha
  rw [norm_mul, norm_prod]
  calc
    _ ≤ ‖a‖ * ∏ k, ‖z‖ ^ m k := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro k _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z k) _
    _ = ‖a‖ * r ^ (∑ k, m k) * (‖z‖ / r) ^ (∑ k, m k) := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne']
      congr 1
      generalize (Finset.univ : Finset (Fin n)) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, pow_add, ih]
    _ ≤ _ := mul_le_mul ha (pow_le_pow_of_le_one hq ((div_le_one hr).2 hz) hm) (pow_nonneg hq _) hB
theorem n7_gauss_sum_limit [IsUltrametricDist K] {ι : Type*} (f : ι → K) (D : ℝ)
    (hD : 0 ≤ D) (h : ∀ i, ‖f i‖ ≤ D) :
    (∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ≤ D) ∧ ‖∑' i, f i‖ ≤ D := by
  classical
  have H : ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ≤ D := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hD
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) ih)
  refine ⟨H, ?_⟩
  by_cases hf : Summable f
  · exact le_of_tendsto hf.hasSum.norm (Eventually.of_forall H)
  · rw [tsum_eq_zero_of_not_summable hf, norm_zero]
    exact hD
end Q484.AddGauss
