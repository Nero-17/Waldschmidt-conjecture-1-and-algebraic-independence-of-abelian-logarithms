import Q484.MixedSlots.ThreeGridMarkedTangentN7
import Q484.MixedSlots.ThreeGridMarkedSquareN7

namespace Q484.ChartPhysical
open Q484.MixedSlots Q484.Crystal IsUltrametricDist
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [DecidableEq K] (W : WeierstrassCurve.Affine K)

theorem threeGridMarkedAffineXN7 (N : ℕ) (hb : ‖W.b₂‖ ≤ 1) (P : W.Point)
    (hx : ‖(N:K)^2 * affineCoords W P false‖ ≤ 1) :
    ‖12*(N:K)^2*movingXN7 W P‖ ≤ 1 := by
  have scale (b : ℕ) (x : K) (h : ‖x‖ ≤ 1) : ‖(b:K)*x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K b)).trans h
  rw [show 12*(N:K)^2*movingXN7 W P =
    12*((N:K)^2 * affineCoords W P false) + (N:K)^2*W.b₂ by
      unfold movingXN7
      ring]
  apply (norm_add_le_max _ _).trans
  apply max_le
  · have h := scale 12 _ hx
    push_cast at h
    exact h
  · have h := scale (N^2) _ hb
    push_cast at h
    exact h

theorem threeGridMarkedAffineSquareN7 (a N : ℕ) (hb : ‖W.b₂‖ ≤ 1)
    (T P : W.Point) (nt : T ≠ 0) (np : P ≠ 0) (hne : T ≠ -P)
    (tx : ‖(N:K)^2 * affineCoords W T false‖ ≤ 1)
    (px : ‖(a:K) * movingXN7 W P‖ ≤ 1)
    (sx : ‖(N:K)^2 * affineCoords W (T+P) false‖ ≤ 1)
    (t p value : K) (ht : ‖12*(N:K)^4*t‖ ≤ 1) (hp : ‖(a:K)*p‖ ≤ 1)
    (law : value = t+p-threeGridMarkedLambdaN7 W T P) :
    ‖((a*(12*N^4):ℕ):K)*value‖ ≤ 1 :=
  threeGridMarkedSquareN7 a N t p (threeGridMarkedLambdaN7 W T P)
    (movingXN7 W T) (movingXN7 W P) (movingXN7 W (T+P)) value ht hp
    (threeGridMarkedAffineXN7 W N hb T tx) px (threeGridMarkedAffineXN7 W N hb (T+P) sx)
    (threeGridMarkedLambdaSqN7 W T P nt np hne) law

#print axioms threeGridMarkedAffineSquareN7
end Q484.ChartPhysical
