import Q484.CrystalFull.JetShiftForm

namespace Q484.CrystalFull
variable {S : Type*} [CommRing S]

set_option maxHeartbeats 850000 in
theorem transportShift_rates (c A B dc dA dB α β h h₂ h₄ h₆ : S)
    (e₂ : 2*h₂ = 1) (e₄ : 4*h₄ = 1) (e₆ : 6*h₆ = 1)
    (hh : 12*h = A*β) (da : dA = -4*α*A-6*β*B) (db : dB = -6*α*B-4*A*h)
    (M : Matrix (Fin 2) (Fin 2) S)
    (m₀ : M 0 0 + M 0 1*c = α) (m₁ : M 0 1 = β)
    (m₂ : -dc-c*M 0 0+M 1 0+(-c*M 0 1+M 1 1)*c = -h)
    (m₃ : -c*M 0 1+M 1 1 = -α) :
    (A^3-27*B^2) • M = jetShiftForm c A B h₂ h₄ h₆ dc dA dB := by
  have ha : (-A^2*dA+18*B*dB)*h₄ = (A^3-27*B^2)*α := by
    have he : -A^2*dA+18*B*dB = (A^3-27*B^2)*α*4 := by
      rw [da,db]
      linear_combination -6*A*B*hh
    rw [he,mul_assoc _ 4,e₄,mul_one]
  have hb : (-6*A*dB+9*dA*B)*h₂ = (A^3-27*B^2)*β := by
    have he : -6*A*dB+9*dA*B = (A^3-27*B^2)*β*2 := by
      rw [da,db]
      linear_combination 2*A^2*hh
    rw [he,mul_assoc _ 2,e₂,mul_one]
  have ht : A*h₂*β*h₆ = h := by
    calc
      _ = A*β*h₂*h₆ := by ring
      _ = h*(2*h₂)*(6*h₆) := by rw [← hh]; ring
      _ = h := by rw [e₂,e₆,mul_one,mul_one]
  have h₀ : M 0 0 = α-β*c := by linear_combination m₀-c*m₁
  have h₃ : M 1 1 = -α+β*c := by linear_combination m₃+c*m₁
  have h₁ : M 1 0 = dc+2*α*c-β*c^2-h := by
    rw [m₃,h₀] at m₂
    linear_combination m₂
  unfold jetShiftForm
  dsimp only
  rw [ha,hb]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [h₀,m₁,h₁,h₃]
  · ring
  · linear_combination (A^3-27*B^2)*ht
  · ring

end Q484.CrystalFull
