import Q484.HeightFull.CoordinatePeriod

namespace Q484.Height
noncomputable section

/-- Leading coefficient of sigma in the additive parameter, including
a simple zero. This gives a basis in each individual geometric fibre. -/
def sigmaLead (S : ℂ → ℂ) (z : ℂ) : ℂ := if S z = 0 then deriv S z else S z

structure SigmaPeriods (S : ℂ → ℂ) (Λ quasi : ℤ × ℤ →+ ℂ) : Prop where
  zero : S 0 = 0
  one : deriv S 0 = 1
  simple : ∀ z, S z = 0 → deriv S z ≠ 0
  diff : Differentiable ℂ S
  shift : ∀ v, ∃ k : ℂ, k ≠ 0 ∧ ∀ z, S (z + Λ v) = k * Complex.exp (quasi v * z) * S z

namespace SigmaPeriods
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h

theorem nz (z : ℂ) : sigmaLead S z ≠ 0 := by
  unfold sigmaLead
  split
  · exact h.simple _ ‹_›
  · assumption

theorem normalized : sigmaLead S 0 = 1 := by simp [sigmaLead,h.zero,h.one]

theorem translate (v : ℤ × ℤ) : ∃ k : ℂ, k ≠ 0 ∧ ∀ z,
    sigmaLead S (z + Λ v) = k * Complex.exp (quasi v * z) * sigmaLead S z := by
  obtain ⟨k,hk,hs⟩ := h.shift v
  refine ⟨k,hk,fun z => ?_⟩
  by_cases hz : S z = 0
  · have left := ((h.diff (z + Λ v)).hasDerivAt).comp z ((hasDerivAt_id' z).add_const (Λ v))
    have right := ((((hasDerivAt_id' z).const_mul (quasi v)).cexp).const_mul k).mul
      (h.diff z).hasDerivAt
    change HasDerivAt (fun x => S (x + Λ v)) _ z at left
    rw [show (fun x => S (x + Λ v)) = _ from funext hs] at left
    have e := left.unique right
    simp only [hz,mul_zero,zero_add,mul_one] at e
    have hz' : S (z + Λ v) = 0 := by rw [hs,hz,mul_zero]
    rw [sigmaLead,if_pos hz',sigmaLead,if_pos hz,e]
  · have hz' : S (z + Λ v) ≠ 0 := by
      rw [hs]
      exact mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _)) hz
    rw [sigmaLead,if_neg hz',sigmaLead,if_neg hz,hs]

end SigmaPeriods

def sigmaInverse (S : ℂ → ℂ) (z w : ℂ) := sigmaLead S z * sigmaLead S w / sigmaLead S (z+w)

namespace SigmaPeriods
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h

theorem axis (w : ℂ) : sigmaInverse S 0 w = 1 := by
  rw [sigmaInverse,h.normalized,zero_add,one_mul,div_self (h.nz _)]

theorem left (z w : ℂ) (v : ℤ × ℤ) :
    sigmaInverse S (z + Λ v) w = sigmaInverse S z w * Complex.exp (-(quasi v * w)) := by
  obtain ⟨k,hk,hs⟩ := h.translate v
  rw [sigmaInverse,sigmaInverse,add_right_comm z (Λ v) w,hs,hs,mul_add,Complex.exp_add,
    Complex.exp_neg]
  have ne := h.nz (z+w)
  have e := Complex.exp_ne_zero (quasi v * z)
  have f := Complex.exp_ne_zero (quasi v * w)
  field_simp

theorem right (z w : ℂ) (v : ℤ × ℤ) :
    sigmaInverse S z (w + Λ v) = sigmaInverse S z w * Complex.exp (-(quasi v * z)) := by
  have symm (a b : ℂ) : sigmaInverse S a b = sigmaInverse S b a := by
    rw [sigmaInverse,sigmaInverse,add_comm a b,mul_comm]
  rw [symm z _,h.left,symm w z]
end SigmaPeriods
end
end Q484.Height
