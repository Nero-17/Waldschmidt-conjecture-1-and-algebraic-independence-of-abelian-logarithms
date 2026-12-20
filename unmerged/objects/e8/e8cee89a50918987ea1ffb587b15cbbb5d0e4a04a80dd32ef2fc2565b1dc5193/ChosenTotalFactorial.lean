import Q484.HeightFull.ChosenTotalRows
import Q484.HeightFull.ChosenTotalUniform
namespace Q484.HeightGrid
open MvPowerSeries Filter Topology
variable {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
theorem chosenTotalSums.factorial {P : PowerSeries (MvPowerSeries (Fin d) K)}
    {a : MvPowerSeries (Fin d) K} (hs : chosenTotalSums P a)
    {M r : ℝ} (hm : 0 < M) (h0 : ∀ h, ‖constantCoeff (PowerSeries.coeff h P)‖ ≤ M)
    (hr : 0 ≤ r) (hrm : r*M < 1) (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i)
    (k : Fin d →₀ ℕ) :
    Summable (fun ij : ℕ × ℕ => ((ij.1.factorial : K)⁻¹) *
      coeff k (PowerSeries.coeff ij.2 (P^ij.1))) := by
  obtain ⟨B,hB,h⟩ := hs.uniformPower hm h0 k
  apply chosenTotalRows _ (fun i => ((hs.pow i k).mul_left _).summable)
    (fun i => (r*M)^i*B)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hr hm.le) hrm).mul_const B
  · intro i j
    rw [norm_mul,mul_pow,mul_assoc]
    exact mul_le_mul (hf i) (h i j) (norm_nonneg _) (by positivity)
#print axioms chosenTotalSums.factorial
end Q484.HeightGrid
