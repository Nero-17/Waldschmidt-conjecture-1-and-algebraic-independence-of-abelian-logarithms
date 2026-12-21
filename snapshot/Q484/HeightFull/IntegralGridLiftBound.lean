import Q484.HeightFull.IntegralGridLift
import Q484.HeightGrid.Contract

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Criterion
variable {I J X Y F : Type} [Field F] [CharZero F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem directionEndpoint_bound (r : ℕ) (terms : Word I J r → Matrix Y X F)
    (σ : F →ₐ[ℚ] ℂ) {B : ℝ} (hterms : ∀ w i j, ‖σ (terms w i j)‖ ≤ B)
    (i : Y) (j : X) :
    ‖σ (directionEndpoint r terms i j)‖ ≤ (Fintype.card (Word I J r) : ℝ) * B := by
  have coeff (w : Word I J r) :
      σ (pureCoordinates (2*r) (direction I J F) w) =
        pureCoordinates (2*r) (direction I J ℂ) w := by
    unfold pureCoordinates
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro a _
    cases w a <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite σ]
  simp only [directionEndpoint, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, coeff]
  refine (norm_sum_le _ _).trans ?_
  have h : ∑ _w : Word I J r, B = (Fintype.card (Word I J r) : ℝ) * B := by
    simp [nsmul_eq_mul]
  rw [← h]
  apply Finset.sum_le_sum
  intro w _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (direction_norm r w)).trans (hterms w i j)

theorem liftEndpoint_bound (r : ℕ) (total : Matrix Y X F) (terms : Word I J r → Matrix Y X F)
    (σ : F →ₐ[ℚ] ℂ) {A B : ℝ}
    (htotal : ∀ i j, ‖σ (total i j)‖ ≤ A) (hterms : ∀ w i j, ‖σ (terms w i j)‖ ≤ B)
    (w : Word I J r) (i : Y) (j : X) :
    ‖σ (liftEndpoint r total terms w i j)‖ ≤
      B + (A + (Fintype.card (Word I J r) : ℝ) * B) := by
  have hd := directionEndpoint_bound r terms σ hterms i j
  unfold liftEndpoint
  rw [Matrix.add_apply, map_add]
  refine (norm_add_le _ _).trans (add_le_add (hterms w i j) ?_)
  split
  · rw [Matrix.sub_apply, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (htotal i j) hd)
  · rw [Matrix.zero_apply, map_zero, norm_zero]
    exact add_nonneg ((norm_nonneg _).trans (htotal i j)) ((norm_nonneg _).trans hd)

#print axioms liftEndpoint_bound
end Q484.HeightGrid
