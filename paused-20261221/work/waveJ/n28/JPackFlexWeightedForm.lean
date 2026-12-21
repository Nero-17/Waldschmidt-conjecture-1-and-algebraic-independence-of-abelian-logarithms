import Q484.CrystalFull.JetShiftForm
namespace Q484.N28
open Q484.CrystalFull
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 1800000 in
theorem flex_weighted_form (u h c A B h₂ h₄ h₆ dc dA dB : R) :
    jetShiftForm (u^2*c) (u^4*A) (u^6*B) h₂ h₄ h₆
      (h*u^2*dc) (h*u^4*dA) (h*u^6*dB) * !![1,0;0,u^2] =
    (h*u^12) • ((!![1,0;0,u^2] : Matrix (Fin 2) (Fin 2) R) *
      jetShiftForm c A B h₂ h₄ h₆ dc dA dB) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetShiftForm,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem flex_weighted_system (u h c A B h₂ h₄ h₆ dc dA dB : R)
    (M : Matrix (Fin 2) (Fin 2) R)
    (hm : (A^3-27*B^2) • M = jetShiftForm c A B h₂ h₄ h₆ dc dA dB) :
    ((u^4*A)^3-27*(u^6*B)^2) • (h • ((!![1,0;0,u^2] : Matrix (Fin 2) (Fin 2) R) * M)) =
    jetShiftForm (u^2*c) (u^4*A) (u^6*B) h₂ h₄ h₆
      (h*u^2*dc) (h*u^4*dA) (h*u^6*dB) * !![1,0;0,u^2] := by
  rw [flex_weighted_form,← hm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

end Q484.N28
