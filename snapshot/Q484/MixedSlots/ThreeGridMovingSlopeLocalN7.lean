import Q484.Crystal.TracePeriodSecant

namespace Q484.MixedSlots
open Q484.Crystal IsUltrametricDist WeierstrassCurve.Affine
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [DecidableEq K] (W : WeierstrassCurve.Affine K)

noncomputable def movingXN7 (P : W.Point) : K :=
  affineCoords W P false + W.b₂ / 12

noncomputable def movingYN7 (P : W.Point) : K :=
  2 * affineCoords W P true + W.a₁ * affineCoords W P false + W.a₃

theorem threeGridMovingSlopeLocalN7 (T P : W.Point) (ht : T ≠ 0) (hp : P ≠ 0)
    (hne : T ≠ -P) (hx : movingXN7 W T ≠ movingXN7 W P)
    (r : ℝ) (hr : 0 ≤ r)
    (tx : ‖movingXN7 W T‖ ≤ r^2) (px : ‖movingXN7 W P‖ ≤ r^2)
    (sx : ‖movingXN7 W (T+P)‖ ≤ r^2) :
    ‖(movingYN7 W T - movingYN7 W P) / (2*(movingXN7 W T - movingXN7 W P))‖ ≤ r := by
  have ne : affineCoords W T false ≠ affineCoords W P false :=
    fun e => hx (by unfold movingXN7; rw [e])
  have eq : ((movingYN7 W T - movingYN7 W P) / (2*(movingXN7 W T - movingXN7 W P)))^2 =
      movingXN7 W (T+P) + movingXN7 W P + movingXN7 W T := by
    unfold movingXN7 movingYN7
    rw [(trace_slope_ball_sum W T P ht hp hne).1,
      trace_period_change W _ _ _ _ ne, sub_add_cancel, sub_add_cancel]
  have h := (norm_add_le_max (movingXN7 W (T+P) + movingXN7 W P) (movingXN7 W T)).trans
    (max_le ((norm_add_le_max _ _).trans (max_le sx px)) tx)
  rw [← eq, norm_pow] at h
  by_contra! bad
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ bad hr (by decide))

theorem threeGridMovingSlopeDenN7 (T P : W.Point) (ht : T ≠ 0) (hp : P ≠ 0)
    (hne : T ≠ -P) (hd : T ≠ P) (hx : movingXN7 W T ≠ movingXN7 W P)
    (r : ℝ) (hr : 0 ≤ r)
    (tx : ‖movingXN7 W T‖ ≤ r^2) (px : ‖movingXN7 W P‖ ≤ r^2)
    (sx : ‖movingXN7 W (T+P)‖ ≤ r^2) (dx : ‖movingXN7 W (T-P)‖ ≤ r^2) :
    ‖movingYN7 W P‖ ≤ r * ‖movingXN7 W T - movingXN7 W P‖ := by
  have ex : movingXN7 W (-P) = movingXN7 W P := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h => rw [Point.neg_some]; rfl
  have ey : movingYN7 W (-P) = -movingYN7 W P := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h =>
      rw [Point.neg_some]
      change 2 * W.negY x y + W.a₁*x + W.a₃ = -(2*y + W.a₁*x + W.a₃)
      unfold WeierstrassCurve.Affine.negY
      ring
  have hs := threeGridMovingSlopeLocalN7 W T P ht hp hne hx r hr tx px sx
  have hd' := threeGridMovingSlopeLocalN7 W T (-P) ht (neg_ne_zero.mpr hp)
    (by simpa using hd) (by rwa [ex]) r hr tx (by rwa [ex]) (by rwa [← sub_eq_add_neg])
  rw [ex, ey] at hd'
  have h := (norm_add_le_max _ _).trans (max_le hd' (show
      ‖-((movingYN7 W T - movingYN7 W P) / (2*(movingXN7 W T - movingXN7 W P)))‖ ≤ r
      by rwa [norm_neg]))
  rw [← sub_eq_add_neg, ← sub_div, show movingYN7 W T - -movingYN7 W P -
    (movingYN7 W T - movingYN7 W P) = 2 * movingYN7 W P by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : K) ≠ 0), norm_div] at h
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).mp h

#print axioms threeGridMovingSlopeLocalN7
#print axioms threeGridMovingSlopeDenN7
end Q484.MixedSlots
