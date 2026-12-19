import Q484.MixedSlots.ThreeGridMarkedNormN7

namespace Q484.ChartPhysical
open IsUltrametricDist

theorem threeGridMarkedSquareN7 {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] (a N : ℕ) (t p s xT xP xSum value : K)
    (ht : ‖12*(N:K)^4*t‖ ≤ 1) (hp : ‖(a:K)*p‖ ≤ 1)
    (tx : ‖12*(N:K)^2*xT‖ ≤ 1) (px : ‖(a:K)*xP‖ ≤ 1)
    (sx : ‖12*(N:K)^2*xSum‖ ≤ 1)
    (square : s^2 = xSum + xP + xT) (law : value = t+p-s) :
    ‖((a*(12*N^4):ℕ):K)*value‖ ≤ 1 := by
  apply threeGridMarkedNormAtN7 a N t p s value ht hp _ law
  have scale (b : ℕ) (x : K) (h : ‖x‖ ≤ 1) : ‖(b:K)*x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K b)).trans h
  have hs (x : K) (h : ‖12*(N:K)^2*x‖ ≤ 1) :
      ‖((a:K)*12*(N:K)^4)^2*x‖ ≤ 1 := by
    convert scale (a^2*12*N^6) _ h using 2
    push_cast
    ring
  have hP : ‖((a:K)*12*(N:K)^4)^2*xP‖ ≤ 1 := by
    convert scale (a*12^2*N^8) _ px using 2
    push_cast
    ring
  have h : ‖((a:K)*12*(N:K)^4*s)^2‖ ≤ 1 := by
    rw [mul_pow, square, mul_add, mul_add]
    exact (norm_add_le_max _ _).trans (max_le
      ((norm_add_le_max _ _).trans (max_le (hs _ sx) hP)) (hs _ tx))
  rw [norm_pow] at h
  nlinarith

#print axioms threeGridMarkedSquareN7
end Q484.ChartPhysical
