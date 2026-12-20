import Mathlib

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

theorem weightedY (A B : PowerSeries K) (g₂ g₃ a : K)
    (hne : B ≠ 0) (hx : X * derivative A - 2*A = C a * B)
    (he : B^2 = 4*A^3 - C g₂ * X^4 * A - C g₃ * X^6) :
    X * derivative B - 3*B = C a * (6*A^2 - C g₂ * X^4 * C (2:K)⁻¹) := by
  have hi : (2 : PowerSeries K) * C (2:K)⁻¹ = 1 := by
    rw [← map_ofNat (C : K →+* PowerSeries K) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hd := congrArg (fun F : PowerSeries K => derivative F) he
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, derivative_C, derivative_X, show derivative (4 : PowerSeries K) = 0 from Derivation.map_natCast _ 4] at hd
  apply mul_left_cancel₀ (mul_ne_zero (by intro h; have h0 := congrArg constantCoeff h; norm_num at h0 : (2 : PowerSeries K) ≠ 0) hne)
  linear_combination X * hd - 6 * he + (12*A^2 - C g₂ * X^4) * hx + C a * B * C g₂ * X^4 * hi

theorem weightedSlope (A B U V M : PowerSeries K) (hm : M*(A-U) = B-V) :
    (X*derivative M-M)*(A-U) = (X*derivative B-3*B) - (X*derivative V-3*V) -
      M*((X*derivative A-2*A)-(X*derivative U-2*U)) := by
  have hd := congrArg (fun F : PowerSeries K => derivative F) hm
  simp only [map_sub, Derivation.leibniz, smul_eq_mul] at hd
  linear_combination X * hd - 3 * hm

theorem weightedChord (A U M i : PowerSeries K) (hi : 2*i=1) (hdi : derivative i=0) :
    let Z := M^2*i^2-A-U
    X*derivative Z-2*Z = M*(X*derivative M-M)*i-(X*derivative A-2*A)-(X*derivative U-2*U) := by
  dsimp only
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, hdi]
  linear_combination M*(X*derivative M-M)*i * hi

#print axioms weightedY
#print axioms weightedSlope
#print axioms weightedChord
end Q484.HeightDisk
