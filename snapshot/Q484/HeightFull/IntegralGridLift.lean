import Q484.SignedFull.RightSlice

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout
noncomputable section
variable {I J X Y F : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r : ℕ) (total : Matrix Y X F) (terms : Word I J r → Matrix Y X F)

def liftEndpoint (w : Word I J r) : Matrix Y X F :=
  terms w + if w = (fun _ => .scalar) then total - directionEndpoint r terms else 0

theorem liftEndpoint_other (w : Word I J r) (h : w ≠ (fun _ => .scalar)) :
    liftEndpoint r total terms w = terms w := by
  simp [liftEndpoint,h]

@[simp] theorem direction_liftEndpoint :
    directionEndpoint r (liftEndpoint r total terms) = total := by
  have h : pureCoordinates (2*r) (direction I J F) (fun _ => .scalar) = 1 := by
    simp [pureCoordinates,direction,rawFrame]
  unfold directionEndpoint liftEndpoint
  rw [show (∑ w, pureCoordinates (2*r) (direction I J F) w •
      (terms w + if w = (fun _ => .scalar) then total - directionEndpoint r terms else 0)) =
      directionEndpoint r terms + (total - directionEndpoint r terms) by
        simp only [smul_add,Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
        · simp [h]
        · intro w _ hw
          simp [hw]]
  abel

#print axioms direction_liftEndpoint
end
end Q484.HeightGrid
