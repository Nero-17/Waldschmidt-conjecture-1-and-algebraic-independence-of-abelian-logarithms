import Q484.MixedSlots.ThreeGridMovingSlopeLocalN7

namespace Q484.MixedSlots
open Q484.Crystal IsUltrametricDist WeierstrassCurve.Affine
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [DecidableEq K] (W : WeierstrassCurve.Affine K)

noncomputable def threeGridMarkedLambdaN7 (T P : W.Point) : K :=
  W.slope (affineCoords W T false) (affineCoords W P false)
    (affineCoords W T true) (affineCoords W P true) + W.a₁ / 2

theorem threeGridMarkedLambdaSqN7 (T P : W.Point) (ht : T ≠ 0) (hp : P ≠ 0)
    (hne : T ≠ -P) :
    (threeGridMarkedLambdaN7 W T P)^2 =
      movingXN7 W (T+P) + movingXN7 W P + movingXN7 W T := by
  unfold threeGridMarkedLambdaN7 movingXN7
  rw [(trace_slope_ball_sum W T P ht hp hne).1, addX]
  change _ = _ + (W.a₁^2 + 4*W.a₂)/12 +
    (affineCoords W P false + (W.a₁^2 + 4*W.a₂)/12) +
    (affineCoords W T false + (W.a₁^2 + 4*W.a₂)/12)
  ring

theorem threeGridMarkedTangentN7 (T P : W.Point) (ht : T ≠ 0) (hp : P ≠ 0)
    (hne : T ≠ -P) (r : ℝ) (hr : 0 ≤ r)
    (tx : ‖movingXN7 W T‖ ≤ r^2) (px : ‖movingXN7 W P‖ ≤ r^2)
    (sx : ‖movingXN7 W (T+P)‖ ≤ r^2) :
    ‖threeGridMarkedLambdaN7 W T P‖ ≤ r := by
  have h := (norm_add_le_max (movingXN7 W (T+P) + movingXN7 W P) (movingXN7 W T)).trans
    (max_le ((norm_add_le_max _ _).trans (max_le sx px)) tx)
  rw [← threeGridMarkedLambdaSqN7 W T P ht hp hne, norm_pow] at h
  by_contra! bad
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ bad hr (by decide))

#print axioms threeGridMarkedTangentN7
end Q484.MixedSlots
