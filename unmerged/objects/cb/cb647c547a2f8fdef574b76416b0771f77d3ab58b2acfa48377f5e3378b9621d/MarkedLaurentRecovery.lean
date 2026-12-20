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

def highPrincipal (P : Periods) (S : Finset ℂ) (a : ℂ → ℕ → ℂ) (z : ℂ) (n : ℕ) :=
  ∑ u ∈ S, a u (n+1) * ((-1:ℂ)^n / ((n+1).factorial : ℂ)) *
    ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[n]) (fun w => wp P (w-u)) z

/-- Elliptic principal parts, including isolated essential singularities.
The contour radius isolates each lift.  The simple term uses the unmodified zeta. -/
def EllipticPrincipalParts (P : Periods) (S : Finset ℂ) : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℝ), 0 < r →
    (∀ u ∈ S, ∀ v ∈ S, ∀ k, u ≠ v ∨ k ≠ 0 → r < ‖u-v-period P k‖) →
    (∀ k z, (∀ u ∈ S, ∀ j, z-u ≠ period P j) → L (z+period P k) = L z) →
    (∀ z, (∀ u ∈ S, ∀ k, z-u ≠ period P k) → AnalyticAt ℂ L z) →
    let a := negativeCoeff L r
    (∑ u ∈ S, a u 0) = 0 ∧ ∃ b : ℂ, ∀ z, (∀ u ∈ S, ∀ k, z-u ≠ period P k) →
      HasSum (highPrincipal P S a z) (L z - (b + ∑ u ∈ S, a u 0 * zeta P (z-u)))

def recoveryCoeff (P : Periods) (S : Finset ℂ) (a : ℂ → ℕ → ℂ) (b : ℂ) : Index → ℂ
  | none => b - ∑ u ∈ S.erase 0, a u 0 * zeta P u
  | some (u,j) => a u j

theorem recovery_partial (a : ℂ → ℕ → ℂ) (b z : ℂ) (h0 : 0 ∈ S)
    (ha : (∑ u ∈ S, a u 0) = 0) (n : ℕ) :
    partialLaurent P S (recoveryCoeff P S a b) z (n+1) =
      (b + ∑ u ∈ S, a u 0 * zeta P (z-u)) +
        ∑ j ∈ Finset.range n, highPrincipal P S a z j := by
  induction n with
  | zero =>
    rw [partialLaurent_first,Finset.sum_range_zero,add_zero,
      ← Finset.add_sum_erase S (fun u => a u 0 * zeta P (z-u)) h0]
    rw [← Finset.add_sum_erase S (fun u => a u 0) h0] at ha
    simp [poleTerm,normalized,order,seed,recoveryCoeff,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
    linear_combination -zeta P z * ha
  | succ n ih =>
    have step := partialLaurent_step (P:=P) (S:=S) (c:=recoveryCoeff P S a b)
      (z:=z) (M:=n+1) (by omega)
    rw [← sub_add_cancel (partialLaurent P S (recoveryCoeff P S a b) z (n+1+1))
      (partialLaurent P S (recoveryCoeff P S a b) z (n+1)), step, ih,
      Finset.sum_range_succ,← add_assoc,add_comm]
    congr 1
    simp [highPrincipal,poleTerm,normalized,order,seed,recoveryCoeff,mul_assoc]

theorem laurentExpansion_of_principal (h : EllipticPrincipalParts P S) :
    LaurentExpansion P S := by
  intro L r B hyp _
  have hr := hyp.small.1
  obtain ⟨ha,b,hb⟩ := h L r hr (fun u hu v hv k hk =>
    lt_trans (by linarith : r < 2*r) (hyp.disjoint u hu v hv k hk)) hyp.periodic hyp.regular
  refine ⟨recoveryCoeff P S (negativeCoeff L r) b,negativeCoeff_bound hyp,?_⟩
  intro z hz
  have reg : ∀ u ∈ S, ∀ k, z-u ≠ period P k := by
    intro u hu k he
    have hle := hz u hu k
    rw [he,sub_self,norm_zero] at hle
    linarith
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [recovery_partial _ _ _ hyp.origin ha]
  simpa only [add_sub_cancel] using (hb z reg).tendsto_sum_nat.const_add
    (b + ∑ u ∈ S, negativeCoeff L r u 0 * zeta P (z-u))
#print axioms laurentExpansion_of_principal
end
end Q484.Height.FW
