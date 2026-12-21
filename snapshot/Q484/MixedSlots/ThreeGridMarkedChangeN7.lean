import Q484.MixedSlots.ThreeGridMarkedNormN7

namespace Q484.ChartPhysical
open Q484.MixedSlots
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem threeGridMarkedShiftIffN7 (a N : ℕ) (a₁ z : K) (ha : ‖a₁‖ ≤ 1) :
    ‖((a*(12*N^4):ℕ):K)*(z+a₁/2)‖ ≤ 1 ↔
      ‖((a*(12*N^4):ℕ):K)*z‖ ≤ 1 := by
  have hh : ‖((a*(12*N^4):ℕ):K)*(a₁/2)‖ ≤ 1 := by
    rw [show ((a*(12*N^4):ℕ):K)*(a₁/2) = ((a*(6*N^4):ℕ):K)*a₁ by
      push_cast
      ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K (a*(6*N^4)))).trans ha
  rw [mul_add]
  constructor
  · intro h
    have hneg := (IsUltrametricDist.norm_add_le_max
      (((a*(12*N^4):ℕ):K)*z+((a*(12*N^4):ℕ):K)*(a₁/2))
      (-(((a*(12*N^4):ℕ):K)*(a₁/2)))).trans
      (max_le h (by rw [norm_neg]; exact hh))
    rwa [add_neg_cancel_right] at hneg
  · intro h
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h hh)

theorem threeGridMarkedChangeN7 (a N : ℕ) (x y u w a₁ a₃ b₂ βT βP βsum : K)
    (hne : x ≠ u) (ha : ‖a₁‖ ≤ 1)
    (ht : ‖12*(N:K)^4*βT‖ ≤ 1) (hp : ‖(a:K)*βP‖ ≤ 1)
    (hs : ‖(a:K)*12*(N:K)^4*((y-w)/(x-u))‖ ≤ 1)
    (law : βsum = βT + βP - ((2*y+a₁*x+a₃)-(2*w+a₁*u+a₃)) /
      (2*((x+b₂/12)-(u+b₂/12)))) :
    βsum+a₁/2 = βT+βP-(y-w)/(x-u) ∧
    ‖((a*(12*N^4):ℕ):K)*βsum‖ ≤ 1 ∧
    ‖((a*(12*N^4):ℕ):K)*(βsum+a₁/2)‖ ≤ 1 := by
  rw [threeShiftFiniteSlopeEqN7 x y u w a₁ a₃ b₂ hne] at law
  have eq : βsum+a₁/2 = βT+βP-(y-w)/(x-u) := by
    rw [law, ← sub_sub, sub_add_cancel]
  have bound := threeGridMarkedNormAtN7 a N βT βP ((y-w)/(x-u)) (βsum+a₁/2)
    ht hp hs eq
  exact ⟨eq,(threeGridMarkedShiftIffN7 a N a₁ βsum ha).mp bound,bound⟩

#print axioms threeGridMarkedChangeN7
end Q484.ChartPhysical
