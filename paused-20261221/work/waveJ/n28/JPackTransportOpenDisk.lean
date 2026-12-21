import JPackTransportSeries

namespace Q484.N22Disk
open Filter Topology
variable {K : Type*} [NormedField K] [CompleteSpace K]

theorem matrixSeries_continuous_zero {q : ℕ} (hq : 1 < q)
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (ha : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → ∀ i j : Fin 2, ∃ m ≤ n/q, ∃ r s : Fin 2,
      ‖a n i j‖ ≤ (q : ℝ) * ‖a m r s‖) :
    ContinuousAt (matrixSeries₂ a) 0 := by
  obtain ⟨M,_,hb,hM⟩ := running_majorant hq a ha hrec
  have hsum : Summable (fun n : ℕ => M n * (1/2 : ℝ)^n) := by
    have hs : Summable (fun n : ℕ => (n : ℝ) * (1/2 : ℝ)^n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(1/2 : ℝ)‖ < 1 by norm_num)
    apply (hs.mul_left (q : ℝ)).congr_atTop
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [hM n hn, mul_assoc]
  change Tendsto (fun z : K => fun i j => ∑' n, a n i j * z^n) (𝓝 0)
    (𝓝 (fun i j => ∑' n, a n i j * (0 : K)^n))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro n
    exact (continuous_const.mul (continuous_id.pow n)).continuousAt
  · have hsmall : ∀ᶠ z : K in 𝓝 0, ‖z‖ < (1/2 : ℝ) :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num : ‖(0 : K)‖ < (1/2 : ℝ)))
    filter_upwards [hsmall] with z hz
    intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul (hb n i j) (pow_le_pow_left₀ (norm_nonneg _) hz.le n)
      (by positivity) ((norm_nonneg _).trans (hb n i j))

theorem transport_open_disk {q : ℕ} (hq : 1 < q)
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (ha : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → ∀ i j : Fin 2, ∃ m ≤ n/q, ∃ r s : Fin 2,
      ‖a n i j‖ ≤ (q : ℝ) * ‖a m r s‖)
    (F : K → Matrix (Fin 2) (Fin 2) K)
    {z : K} (hz : ‖z‖ < 1)
    (hF : ∀ t : K, ‖t‖ < 1 →
      F t 0 0 * F t 1 1 - F t 1 0 * F t 0 1 = (q : K))
    (hn : (q : K) ≠ 0)
    (he : ∀ t : K, ‖t‖ < 1 → F t * matrixSeries₂ a t = matrixSeries₂ a (t ^ q) * F 0) :
    (matrixSeries₂ a z).det = 1 ∧ ((matrixSeries₂ a z)⁻¹).det = 1 ∧
    (∀ i j, Summable (fun n => ‖a n i j * z ^ n‖)) ∧
    (∀ i j, HasSum (fun n => (a n).adjugate i j * z ^ n) ((matrixSeries₂ a z)⁻¹ i j)) ∧
    (∀ n : ℕ, 0 < n → ∀ i j, ‖(a n).adjugate i j‖ ≤ (q : ℝ) * n) := by
  exact transport_series_and_inverse hq a ha hrec F
    (matrixSeries_continuous_zero hq a ha hrec) hz hF hn he

end Q484.N22Disk
