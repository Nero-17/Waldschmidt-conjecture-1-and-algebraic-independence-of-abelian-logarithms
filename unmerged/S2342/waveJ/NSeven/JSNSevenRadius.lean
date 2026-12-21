import JQNSevenRadius
namespace Q484.AddGauss
theorem n7_gauss_quadratic_remainder
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (b : (Fin n → ℕ) → K) (z : Fin n → K)
    (r B : ℝ) (hr : 0 < r) (hz : ‖z‖ ≤ r)
    (hb : ∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B) :
    (∀ s : Finset {m : Fin n → ℕ // 2 ≤ ∑ k, m k},
      ‖∑ m ∈ s, b m.val * ∏ k, z k ^ m.val k‖ ≤
        B * (‖z‖ / r) ^ 2) ∧
    ‖∑' m : {m : Fin n → ℕ // 2 ≤ ∑ k, m k},
      b m.val * ∏ k, z k ^ m.val k‖ ≤
        B * (‖z‖ / r) ^ 2 := by
  have hB : 0 ≤ B :=
    (mul_nonneg (norm_nonneg (b 0))
      (pow_nonneg hr.le _)).trans (hb 0)
  exact n7_gauss_sum_limit
    (fun m : {m : Fin n → ℕ // 2 ≤ ∑ k, m k} =>
      b m.val * ∏ k, z k ^ m.val k)
    (B * (‖z‖ / r) ^ 2) (by positivity)
    (fun m => n7_gauss_monomial (b m.val) m.val z r B
      hr hz m.property (hb m.val))
end Q484.AddGauss
