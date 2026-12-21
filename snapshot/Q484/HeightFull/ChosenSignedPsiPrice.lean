import Q484.Scales.LogScale

namespace Q484.HeightGrid

theorem chosen_signed_psi_price {T R n vars d J deg : ℝ}
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hn : n ≤ R) (hv : vars ≤ R)
    (hd : d ≤ T) (hJ : J ≤ T) (hg : deg ≤ T) :
    n*R + (vars*R + (n*R+(J*R+T+(d+J*4)*R)+(n*R+deg+J*R+J*R)) + deg*R)
      ≤ 16*T*R^2 := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have ht : 0 ≤ T := zero_le_one.trans hT
  calc
    _ ≤ 4*R^2 + 9*T*R + 2*T := by
      linarith only [mul_le_mul_of_nonneg_right hn hr, mul_le_mul_of_nonneg_right hv hr,
        mul_le_mul_of_nonneg_right hd hr, mul_le_mul_of_nonneg_right hJ hr,
        mul_le_mul_of_nonneg_right hg hr, hg]
    _ ≤ _ := by
      have h₁ : R^2 ≤ T*R^2 := le_mul_of_one_le_left (sq_nonneg _) hT
      have h₂ : T*R ≤ T*R^2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by decide)) ht
      have h₃ : T ≤ T*R := le_mul_of_one_le_right ht hR
      linarith only [h₁,h₂,h₃,ht]

#print axioms chosen_signed_psi_price
end Q484.HeightGrid
