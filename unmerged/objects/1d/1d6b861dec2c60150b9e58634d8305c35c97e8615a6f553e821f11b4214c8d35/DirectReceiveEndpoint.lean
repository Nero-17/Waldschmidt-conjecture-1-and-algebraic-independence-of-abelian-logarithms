import Q484.SignedFull.RightSlice

namespace Q484.HeightGrid.Direct
open Q484.Crystal Q484.Readout Q484.Tensor
open scoped Classical

theorem receive_endpoint {I J X Y F K : Type} [Field F] [CharZero F] [Field K]
    [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (σ : F →+* K) (z : F) (out : Word I J r → Matrix Y X F) :
    (z • directionEndpoint r out).map σ =
      ∑ w, pureCoordinates (2*r) (direction I J K) w • (z • out w).map σ := by
  have h : ∀ j, σ (direction I J F j) = direction I J K j := by
    intro j
    cases j <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite]
  ext i j
  simp only [directionEndpoint,Matrix.map_apply,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,map_mul,map_sum,Finset.mul_sum,pureCoordinates,map_prod,h]
  apply Finset.sum_congr rfl
  intro w _
  ring

#print axioms receive_endpoint
end Q484.HeightGrid.Direct
