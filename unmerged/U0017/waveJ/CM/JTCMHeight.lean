import JSCMDisk

open Filter Finset
open scoped Topology
namespace Q484.JointCrystal
variable {F : Type*} [NormedField F]

theorem cm_factorial_geometric (p : ℝ) (hp : 1 < p) (n : ℕ)
    (hv : ‖(n.factorial : F)⁻¹‖ ≤ p ^ ((n : ℝ) / (p - 1))) :
    ‖(n.factorial : F)⁻¹‖ ≤ (p ^ (1 / (p - 1) : ℝ)) ^ n := by
  have h : 0 ≤ p := le_trans zero_le_one hp.le
  rw [← Real.rpow_mul_natCast h, show (1 / (p - 1)) * (n : ℝ) =
    (n : ℝ) / (p - 1) by ring]
  exact hv

theorem cm_exp_disk_of_factorial_valuation [CompleteSpace F]
    (t q : F) (M p : ℝ) (ht : ‖t‖ ≤ M) (hp : 1 < p)
    (hv : ∀ n : ℕ, ‖(n.factorial : F)⁻¹‖ ≤ p ^ ((n : ℝ) / (p - 1)))
    (hr : M * p ^ (1 / (p - 1) : ℝ) * ‖q‖ < 1) :
    Tendsto (fun N => ∑ n ∈ range N, ((-t)^n / (n.factorial : F)) * q^n)
      atTop (𝓝 (∑' n : ℕ, ((-t)^n / (n.factorial : F)) * q^n)) := by
  exact cm_exp_disk t q M _ ht (Real.rpow_nonneg (le_trans zero_le_one hp.le) _)
    (fun n => cm_factorial_geometric p hp n (hv n)) hr

end Q484.JointCrystal
