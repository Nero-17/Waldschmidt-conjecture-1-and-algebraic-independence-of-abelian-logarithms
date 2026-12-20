import Q484.HeightFull.SigmaCocycle

namespace Q484.Height
noncomputable section
namespace SigmaPeriods
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h

theorem product (z v w : ℂ) :
    sigmaMultiply S z v w =
      sigmaLead S z * sigmaLead S v * sigmaLead S w * sigmaLead S (z+v+w) /
        (sigmaLead S (z+w) * sigmaLead S (v+w) * sigmaLead S (z+v)) := by
  unfold sigmaMultiply sigmaInverse
  field_simp [h.nz]

theorem swap (z v w : ℂ) : sigmaMultiply S z v w = sigmaMultiply S v z w := by
  rw [sigmaMultiply,sigmaMultiply,mul_comm,add_comm z v]

theorem cycle (z v w : ℂ) : sigmaMultiply S z v w = sigmaMultiply S v w z := by
  rw [h.product,h.product]
  rw [show v+w+z=z+v+w by abel,add_comm v z,add_comm w z]
  ring

theorem zero_first (v w : ℂ) : sigmaMultiply S 0 v w = 1 := by
  rw [h.product,h.normalized,zero_add,zero_add]
  field_simp [h.nz]

theorem zero_total (z v : ℂ) (odd : ∀ t, S (-t) = -S t)
    (hz : S z ≠ 0) (hv : S v ≠ 0) (hs : S (z+v) ≠ 0) :
    sigmaMultiply S z v (-(z+v)) = -1 := by
  rw [h.product,add_neg_cancel,h.normalized,show z + -(z+v) = -v by abel,
    show v + -(z+v) = -z by abel]
  simp only [sigmaLead,odd,neg_eq_zero,hz,hv,hs,if_false]
  field_simp

theorem opposite (z w : ℂ) (odd : ∀ t, S (-t) = -S t)
    (hz : S z ≠ 0) (hw : S w ≠ 0) :
    sigmaMultiply S z (-z) w =
      -(S z ^ 2 * S w ^ 2) / (sigmaLead S (w+z) * sigmaLead S (w-z)) := by
  rw [h.product,add_neg_cancel,zero_add,h.normalized,add_comm z w,
    show -z+w=w-z by abel,mul_one]
  have h₁ : sigmaLead S (-z) = -S z := by simp [sigmaLead,odd,hz]
  rw [h₁,show sigmaLead S z = S z by simp [sigmaLead,hz],
    show sigmaLead S w = S w by simp [sigmaLead,hw]]
  ring

theorem repeated (z : ℂ) (odd : ∀ t, S (-t) = -S t) (hz : S z ≠ 0) :
    sigmaMultiply S z (-z) z = -(sigmaLead S (2*z) / S z ^ 4)⁻¹ := by
  rw [h.opposite z z odd hz hz,sub_self,h.normalized,mul_one,← two_mul,inv_div]
  ring
end SigmaPeriods
end
end Q484.Height
