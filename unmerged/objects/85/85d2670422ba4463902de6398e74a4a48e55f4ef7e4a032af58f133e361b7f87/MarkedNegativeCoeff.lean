import Q484.HeightComplex.MarkedLaurentFirst
import Q484.HeightComplex.MarkedLaurentStep
namespace Q484.Height.FW
open Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def negativeCoeff (L : ℂ → ℂ) (r : ℝ) (u : ℂ) (j : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (fun w => L w * (w-u)^j) u r

variable {P : Periods} {S : Finset ℂ} {L : ℂ → ℂ} {r B : ℝ}

theorem negativeCoeff_bound (h : Hyp P S L r B) (u : ℂ) (hu : u ∈ S) (j : ℕ) :
    ‖negativeCoeff L r u j‖ ≤ B * r^(j+1) := by
  rw [pow_succ,← mul_assoc,mul_comm _ r]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h.small.1.le
  intro w hw
  have he : ‖w-u‖ = r := mem_sphere_iff_norm.mp hw
  rw [norm_mul,norm_pow,he]
  refine mul_le_mul_of_nonneg_right (h.bound w ?_) (pow_nonneg h.small.1.le _)
  intro v hv k
  by_cases hm : u ≠ v ∨ k ≠ 0
  · have lt := h.disjoint u hu v hv k hm
    have hle := norm_sub_le (w-v-period P k) (w-u)
    rw [show w-v-period P k-(w-u) = u-v-period P k by ring,he] at hle
    linarith
  push Not at hm
  obtain ⟨rfl,rfl⟩ := hm
  simp [period,he]

def laurentCircle (P : Periods) (L : ℂ → ℂ) (r : ℝ) (u z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (fun w => L w * zeta P (z-w)) u r

#print axioms negativeCoeff_bound
end
end Q484.Height.FW
