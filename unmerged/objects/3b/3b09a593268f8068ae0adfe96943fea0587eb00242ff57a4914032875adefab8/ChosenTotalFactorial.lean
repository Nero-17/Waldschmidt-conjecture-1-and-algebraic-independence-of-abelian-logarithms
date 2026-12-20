import Q484.HeightFull.ChosenTotalRows
import Q484.HeightFull.ChosenTotalUniform
namespace Q484.HeightGrid
open MvPowerSeries Filter Topology
variable {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
set_option backward.isDefEq.respectTransparency true
theorem chosenFactorialRows {M r B : ℝ}
    (hm : 0 < M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i)
    (f : ℕ → ℕ → K) (hs : ∀ i, Summable (f i)) (h : ∀ i j, ‖f i j‖ ≤ M^i*B) :
    Summable (fun ij : ℕ × ℕ => ((ij.1.factorial : K)⁻¹) * f ij.1 ij.2) := by
  refine chosenTotalRows _ (fun i => (hs i).mul_left ((i.factorial : K)⁻¹))
    (fun i => (r*M)^i*B) ?_ ?_
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hr hm.le) hrm).mul_const B
  · intro i j
    rw [norm_mul,mul_pow,mul_assoc]
    exact mul_le_mul (hf i) (h i j) (norm_nonneg _) (by positivity)

theorem chosenTotalSums.factorial {P : PowerSeries (MvPowerSeries (Fin d) K)}
    {a : MvPowerSeries (Fin d) K} (hs : chosenTotalSums P a)
    {M r : ℝ} (hm : 0 < M) (h0 : ∀ h, ‖constantCoeff (PowerSeries.coeff h P)‖ ≤ M)
    (hr : 0 ≤ r) (hrm : r*M < 1) (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i)
    (k : Fin d →₀ ℕ) :
    Summable (fun ij : ℕ × ℕ => ((ij.1.factorial : K)⁻¹) *
      coeff k (PowerSeries.coeff ij.2 (P^ij.1))) := by
  obtain ⟨B,hB,h⟩ := hs.uniformPower hm h0 k
  exact chosenFactorialRows hm hr hrm hf
    (fun i j => coeff k (PowerSeries.coeff j (P^i))) (fun i => (hs.pow i k).summable) h
#print axioms chosenTotalSums.factorial
end Q484.HeightGrid
