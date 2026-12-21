import Q484.HeightFull.IntegralGridLift
import Q484.HeightGrid.AbsorbScalar

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout
variable {I J X Y F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem liftEndpoint_local (r : ℕ) (total : Matrix Y X F)
    (terms : Word I J r → Matrix Y X F) (ρ : F →+* K)
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ i j, ‖ρ (total i j)‖ ≤ B)
    (hw : ∀ w, w ≠ (fun _ => .scalar) → ∀ i j, ‖ρ (terms w i j)‖ ≤ B)
    (w : Word I J r) (i : Y) (j : X) :
    ‖ρ (liftEndpoint r total terms w i j)‖ ≤ B := by
  by_cases h : w = (fun _ => .scalar)
  · subst w
    let P := fun l : Word I J r =>
      if l = (fun _ => .scalar) then (0 : K) else ρ (terms l i j)
    have hp (l : Word I J r) : ‖P l‖ ≤ B := by
      unfold P
      split
      · simpa using hb
      · exact hw l ‹_› i j
    have he : ρ (directionEndpoint r terms i j) -
        ∑ l, P l * pureCoordinates (2*r) (direction I J K) l =
        ρ (terms (fun _ => .scalar) i j) := by
      have hc (l : Word I J r) : ρ (pureCoordinates (2*r) (direction I J F) l) =
          pureCoordinates (2*r) (direction I J K) l := by
        unfold pureCoordinates
        rw [map_prod]
        apply Finset.prod_congr rfl
        intro a _
        cases l a <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite ρ]
      simp only [directionEndpoint,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        map_sum,map_mul,hc,← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
      · simp [P,pureCoordinates,direction,rawFrame]
      · intro l _ hl
        simp [P,hl,mul_comm]
    simp only [liftEndpoint,if_true,Matrix.add_apply,Matrix.sub_apply,map_add,map_sub]
    rw [← he]
    rw [show ∀ a b c : K, a - b + (c - a) = c + -b from by intros; ring]
    exact (ultra _ _).trans (max_le (ht i j) (by
      rw [norm_neg]; exact original_bound r P ultra hb hp))
  · rw [liftEndpoint_other r total terms w h]
    exact hw w h i j

#print axioms liftEndpoint_local
end Q484.HeightGrid
