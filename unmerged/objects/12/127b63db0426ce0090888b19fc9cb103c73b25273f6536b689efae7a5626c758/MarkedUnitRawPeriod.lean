import Q484.HeightFull.SigmaPeriods
namespace Q484.Height
noncomputable section

def sigmaRawNum (S : ℂ → ℂ) (z v q : ℂ) := S z * S v * S q * S (z+v+q)
def sigmaRawDen (S : ℂ → ℂ) (z v q : ℂ) := S (z+q) * S (v+q) * S (z+v)

namespace SigmaPeriods
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h

theorem raw_period (z v q : ℂ) (a : ℤ × ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ sigmaRawNum S (z+Λ a) v q = c * sigmaRawNum S z v q ∧
      sigmaRawDen S (z+Λ a) v q = c * sigmaRawDen S z v q := by
  obtain ⟨k,hk,shift⟩ := h.shift a
  refine ⟨k^2 * Complex.exp (quasi a * z + quasi a * (z+v+q)),
    mul_ne_zero (pow_ne_zero _ hk) (Complex.exp_ne_zero _), ?_, ?_⟩
  · unfold sigmaRawNum
    rw [show z+Λ a+v+q = z+v+q+Λ a by ring,shift,shift,Complex.exp_add]
    ring
  · unfold sigmaRawDen
    rw [add_right_comm z (Λ a) q, add_right_comm z (Λ a) v,shift,shift,
      show quasi a * z + quasi a * (z+v+q) = quasi a * (z+q) + quasi a * (z+v) by ring,
      Complex.exp_add]
    ring

theorem raw_cross (z v q : ℂ) (a : ℤ × ℤ) :
    sigmaRawNum S (z+Λ a) v q * sigmaRawDen S z v q =
    sigmaRawNum S z v q * sigmaRawDen S (z+Λ a) v q := by
  obtain ⟨c,_,hn,hd⟩ := h.raw_period z v q a
  rw [hn,hd]
  ring

theorem raw_den_ne (z v q : ℂ) (a : ℤ × ℤ) :
    sigmaRawDen S (z+Λ a) v q ≠ 0 ↔ sigmaRawDen S z v q ≠ 0 := by
  obtain ⟨c,hc,_,hd⟩ := h.raw_period z v q a
  rw [hd,mul_ne_zero_iff]
  exact and_iff_right hc

#print axioms raw_cross
#print axioms raw_den_ne
end SigmaPeriods
end
end Q484.Height
