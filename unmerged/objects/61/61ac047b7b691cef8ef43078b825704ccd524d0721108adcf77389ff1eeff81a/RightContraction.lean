import Q484.HeightFull.ReceiveSignedSite
import Q484.HeightFull.ReceiveChart

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
noncomputable section
variable {I J V X F : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

def rightWord (raw : Word I J r → Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) (w : Word I J r) :=
  raw w * corr.map (C : F →+* MvPolynomial V F) +
    (if w = (fun _ => .scalar) then lift else 0).map (C : F →+* MvPolynomial V F)

def rawDirection (raw : Word I J r → Matrix X X (MvPolynomial V F)) :=
  Matrix.of fun i j => ∑ w, raw w i j * C (pureCoordinates (2*r) (direction I J F) w)

theorem right_direction (raw : Word I J r → Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) :
    rawDirection r (rightWord r raw corr lift) =
      rawDirection r raw * corr.map C + lift.map C := by
  ext i j : 1
  have unit : pureCoordinates (2*r) (direction I J F) (fun _ => .scalar) = 1 := by
    simp [pureCoordinates,direction,rawFrame]
  simp only [rawDirection,rightWord,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,
    Matrix.map_apply,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
    · simp [unit]
    · intro b _ hb
      simp [hb]

theorem right_chart_words (raw : Word I J r → Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) (i j : X) :
    let D := rawDirection r raw * corr.map C + lift.map C
    let T := fun w => chartSubstitution row col scale u (rightWord r raw corr lift w i j)
    chartWords r id (chartSubstitution row col scale u (D i j)) T = T := by
  intro D T
  refine chartWords_same r id _ T ?_
  rw [rename_id,AlgHom.id_apply,show D = _ from (right_direction r raw corr lift).symm]
  simp only [rawDirection,Matrix.of_apply,chartSubstitution,map_sum,map_mul,aeval_C,T]
  rfl

end
end Q484.HeightGrid
