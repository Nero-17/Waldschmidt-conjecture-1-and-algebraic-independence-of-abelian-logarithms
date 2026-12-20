import Q484.CrystalFull.TransportTangent

namespace Q484.CrystalFull
open Q484.Crystal

set_option maxHeartbeats 1400000 in
theorem jetTorsionError {F K : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]
    (D : Derivation F K K) (A B α β X Y b : K)
    (curve : Y^2 = 4*X^3 - A*X - B) (smooth : A^3 - 27*B^2 ≠ 0)
    (dA : D A = -4*α*A - 6*β*B) (dB : D B = -6*α*B - β*A^2/3) :
    ∃! u : K × K,
      D X = β*Y*b - 2*β*X^2 - 2*α*X + A*β/3 + Y*u.1 ∧
      D Y = β*(6*X^2-A/2)*b - (3*α+3*β*X)*Y + (6*X^2-A/2)*u.1 ∧
      D b = (β*X-α)*b - β*Y/2 + X*u.1 + u.2 := by
  have h4 : D 4 = 0 := by
    rw [show (4 : K) = 1+1+1+1 by norm_num]
    simp only [map_add, Derivation.map_one_eq_zero, add_zero]
  have hd := congrArg D curve
  simp only [pow_two, pow_three, map_sub, Derivation.leibniz, smul_eq_mul, h4, dA, dB] at hd
  have ht : 2*Y*(D Y - (β*(6*X^2-A/2)*b - (3*α+3*β*X)*Y)) =
      (12*X^2-A)*(D X - (β*Y*b - 2*β*X^2 - 2*α*X + A*β/3)) := by
    linear_combination hd + (6*α+6*β*X)*curve
  obtain ⟨u,⟨hx,hy,hb⟩,hu⟩ := transport_tangent_coordinates A B X Y _ _
    (D b - ((β*X-α)*b - β*Y/2)) curve smooth ht
  refine ⟨u, ⟨by linear_combination hx, by linear_combination hy, by linear_combination hb⟩, ?_⟩
  rintro v ⟨hx',hy',hb'⟩
  apply hu v
  exact ⟨by linear_combination hx', by linear_combination hy', by linear_combination hb'⟩

end Q484.CrystalFull
