import JPackCoefficientBound

namespace Q484.N22Disk
open Filter Topology
variable {K : Type*} [NormedField K] [CompleteSpace K]

theorem transport_series_and_inverse {q : ℕ} (hq : 1 < q)
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (ha : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → ∀ i j : Fin 2, ∃ m ≤ n/q, ∃ r s : Fin 2,
      ‖a n i j‖ ≤ (q : ℝ) * ‖a m r s‖)
    (F : K → Matrix (Fin 2) (Fin 2) K)
    (hp : ContinuousAt (matrixSeries₂ a) 0) {z : K} (hz : ‖z‖ < 1)
    (hF : ∀ t : K, ‖t‖ < 1 →
      F t 0 0 * F t 1 1 - F t 1 0 * F t 0 1 = (q : K))
    (hn : (q : K) ≠ 0)
    (he : ∀ t : K, ‖t‖ < 1 → F t * matrixSeries₂ a t = matrixSeries₂ a (t ^ q) * F 0) :
    (matrixSeries₂ a z).det = 1 ∧ ((matrixSeries₂ a z)⁻¹).det = 1 ∧
    (∀ i j, Summable (fun n => ‖a n i j * z ^ n‖)) ∧
    (∀ i j, HasSum (fun n => (a n).adjugate i j * z ^ n) ((matrixSeries₂ a z)⁻¹ i j)) ∧
    (∀ n : ℕ, 0 < n → ∀ i j, ‖(a n).adjugate i j‖ ≤ (q : ℝ) * n) := by
  have h0 : matrixSeries₂ a 0 = 1 := by
    ext i j
    change (∑' n, a n i j * (0 : K)^n) = _
    rw [tsum_eq_single 0]
    · simp [ha]
    · intro n h
      simp [zero_pow h]
  obtain ⟨hd,hi⟩ := orbit_transport_det _ F hp h0 hz hq hF hn he
  obtain ⟨M,_,hb,hM⟩ := running_majorant hq a ha hrec
  have hsum (i j : Fin 2) : Summable (fun n => ‖a n i j * z ^ n‖) := by
    have hs : Summable (fun n : ℕ => (n : ℝ) * ‖z‖ ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖‖z‖‖ < 1 by simpa using hz)
    apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (q : ℝ) * ((n : ℝ) * ‖z‖ ^ n)) (hs.mul_left _)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hb n i j).trans_eq (hM n h)) (by positivity)
  have hs (i j : Fin 2) : HasSum (fun n => a n i j * z ^ n) (matrixSeries₂ a z i j) :=
    (hsum i j).of_norm.hasSum
  refine ⟨hd,hi,hsum,?_,?_⟩
  · intro i j
    rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul]
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using hs 1 1
    · simpa [Matrix.adjugate_fin_two, neg_mul] using (hs 0 1).neg
    · simpa [Matrix.adjugate_fin_two, neg_mul] using (hs 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hs 0 0
  · intro n h i j
    rw [← hM n h]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> apply hb

end Q484.N22Disk
