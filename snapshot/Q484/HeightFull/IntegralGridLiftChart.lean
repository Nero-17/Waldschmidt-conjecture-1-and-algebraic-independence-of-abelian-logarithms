import Q484.HeightFull.IntegralGridLift
import Q484.HeightFull.ChartWords

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Tensor MvPolynomial
variable {I J F V K X Y : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem liftEndpoint_chart (r : ℕ) (total : Matrix Y X F)
    (terms : Word I J r → Matrix Y X F) (i : Y) (j : X)
    (ρ : F →+* K) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (ht : ρ (total i j) = φ (rename u D))
    (hw : ∀ w, w ≠ (fun _ => .scalar) → ρ (terms w i j) = φ (T w))
    (w : Word I J r) :
    ρ (liftEndpoint r total terms w i j) = φ (chartWords r u D T w) := by
  have hc (l : Word I J r) :
      φ (C (pureCoordinates (2*r) (direction I J F) l)) =
        ρ (pureCoordinates (2*r) (direction I J F) l) := by
    change (φ.comp C) _ = _
    unfold pureCoordinates
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl ?_
    intro a _
    rw [← direction_cast (K := F), map_ratCast, map_ratCast]
  by_cases h : w = (fun _ => .scalar)
  · subst w
    have hs : ρ (directionEndpoint r terms i j) -
        φ (∑ l, T l * C (pureCoordinates (2*r) (direction I J F) l)) =
        ρ (terms (fun _ => .scalar) i j) - φ (T (fun _ => .scalar)) := by
      simp only [directionEndpoint, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, map_sum, map_mul, hc, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
      · simp [pureCoordinates, direction, rawFrame]
      · intro l _ hl
        rw [hw l hl, mul_comm, sub_self]
    simp only [liftEndpoint, chartWords, if_true, Matrix.add_apply, Matrix.sub_apply,
      map_add, map_sub, ht]
    linear_combination -hs
  · simp [liftEndpoint, chartWords, h, hw w h]

#print axioms liftEndpoint_chart
end Q484.HeightGrid
