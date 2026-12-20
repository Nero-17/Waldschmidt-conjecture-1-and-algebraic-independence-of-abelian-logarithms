import Mathlib
namespace Q484.Katz
open MvPowerSeries
variable {σ ι K : Type} [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 1200000
theorem entry77FixedProduct (s : Finset ι) (A X Y : ι → MvPowerSeries σ K)
    (J : ℕ) (P R : ℝ) (hr : 0 ≤ R)
    (ha : ∀ i ∈ s, ∀ d : σ →₀ ℕ, d.degree ≤ J → ‖coeff d (A i)‖ ≤ (2:ℝ)^R)
    (he : ∀ i ∈ s, ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖coeff d (X i) - coeff d (Y i)‖ ≤ (2:ℝ)^(-40*(P+R/40)))
    (d : σ →₀ ℕ) (hd : d.degree ≤ J) :
    ‖coeff d (∑ i ∈ s, A i * X i) - coeff d (∑ i ∈ s, A i * Y i)‖ ≤ (2:ℝ)^(-40*P) := by
  classical
  rw [← map_sub, ← Finset.sum_sub_distrib, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  rw [← mul_sub, coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro z hz
  have hz' : z.1 + z.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  have hs : z.1.degree + z.2.degree ≤ J := by rw [← map_add,hz']; exact hd
  rw [map_sub,norm_mul]
  refine (mul_le_mul (ha i hi z.1 (by omega)) (he i hi z.2 (by omega)) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (congrArg (fun x : ℝ => (2:ℝ)^x) (by ring))
#print axioms entry77FixedProduct
end Q484.Katz

