import JActualNative17HPFactor
import Q484.HeightGrid.HValue
namespace Q484.HeightGrid
open Q484.Native1421 PowerSeries Filter
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

private theorem n17DiskBound {B : ℝ} (hB : 0 ≤ B) (q : K) (hd : B * ‖q‖ < 1)
    (H : PowerSeries K) (h : ∀ n, ‖coeff n H‖ ≤ B^n) : ‖hValue H q‖ ≤ 1 := by
  have hs := hValue_summable (P := H) (A := 1) (fun n => by simpa using h n) hB hd
  apply le_of_tendsto hs.of_norm.hasSum.norm
  filter_upwards with s
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro n _
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (h n) (by positivity : 0 ≤ ‖q‖ ^ n)).trans
    (by rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg hB (norm_nonneg _)) hd.le)

theorem n17Rows {R J : Type} (good : Set R) (N : ℕ) (hN : 0 < N)
    (ρ exponential y : R → J → K) (P Q : R → J → PowerSeries K) (q : J → K)
    {B : ℝ} (hB : 0 ≤ B) (disk : ∀ j, B * ‖q j‖ < 1)
    (row : ∀ r ∈ good, ∀ j, ρ r j ^ N = 1 ∧ ‖exponential r j‖ = 1 ∧
      constantCoeff (P r j) = 1 ∧ constantCoeff (Q r j) = 1 ∧
      (∀ n, ‖coeff n (P r j)‖ ≤ B^n) ∧ (∀ n, ‖coeff n (Q r j)‖ ≤ B^n) ∧
      y r j = ρ r j * exponential r j * hValue (P r j * Q r j) (q j)) :
    ∀ r ∈ good, ∀ j, ‖y r j‖ = 1 ∧ ‖(y r j)⁻¹‖ = 1 := by
  intro r hr j
  obtain ⟨hρ,he,hP,hQ,hp,hq,hy⟩ := row r hr j
  have hu : ‖ρ r j‖ = 1 := by
    apply (pow_left_strictMonoOn₀ hN.ne').injOn (norm_nonneg _) zero_le_one
    change ‖ρ r j‖ ^ N = (1 : ℝ) ^ N
    rw [← norm_pow,hρ,norm_one,one_pow]
  obtain ⟨h,h'⟩ := hpSeries_factor_bound _ _ hP hQ hB hp hq
  have hs := hValue_summable (P := P r j * Q r j) (A := 1) (fun n => by simpa using h n) hB (disk j)
  have ht := hValue_summable (P := (P r j * Q r j)⁻¹) (A := 1) (fun n => by simpa using h' n) hB (disk j)
  have hm := hValue_mul ht hs
  rw [(hpSeries_factor _ _ hP hQ).2.2.1] at hm
  have hone : hValue (1 : PowerSeries K) (q j) = 1 := by
    unfold hValue
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one,hn]
  have hnorm := congrArg norm hm
  rw [hone,norm_one,norm_mul] at hnorm
  have hz : ‖hValue (P r j * Q r j) (q j)‖ = 1 := by
    refine le_antisymm (n17DiskBound hB _ (disk j) _ h) ?_
    exact hnorm.trans_le (mul_le_of_le_one_left (norm_nonneg _) (n17DiskBound hB _ (disk j) _ h'))
  rw [hy,norm_inv,norm_mul,norm_mul,hu,he,hz,one_mul,one_mul,inv_one]
  exact ⟨rfl,rfl⟩
end Q484.HeightGrid
