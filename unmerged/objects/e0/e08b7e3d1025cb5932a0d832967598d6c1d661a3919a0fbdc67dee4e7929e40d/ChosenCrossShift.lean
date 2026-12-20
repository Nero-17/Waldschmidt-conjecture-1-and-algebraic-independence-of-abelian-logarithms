import Q484.HeightFull.ReceiveSignedSite
import Q484.HeightGrid.SamplesMatrix

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Matrix
noncomputable section
variable {I J K : Type} [CommRing K] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype J] [DecidableEq J] (row col : J → I)

def chartShiftVector (z : MarkParam I J → K) : Col I J → K
  | .log i a => chartArgument row col 1 z (some (.inl (i,a)))
  | .center j => chartArgument row col 1 z (some (.inr j))
  | _ => 0

def chartShiftMatrix (z : MarkParam I J → K) : Matrix (Col I J) (Col I J) K :=
  1 + Matrix.vecMulVec (chartShiftVector row col z) (Pi.single .scalar 1)

theorem chosenCrossShift (z : MarkParam I J → K) :
    shearMatrix row col z = crossMatrix row col z Finset.univ * chartShiftMatrix row col z := by
  ext i j
  rw [shearMatrix,LinearMap.toMatrix'_apply,chartShiftMatrix,mul_add,Matrix.mul_one,
    Matrix.add_apply,Matrix.mul_vecMulVec]
  change cross row col z Finset.univ (Pi.single j 1) i +
    shift z i * (Pi.single j (1 : K) : Col I J → K) .scalar = _
  have hv : crossMatrix row col z Finset.univ *ᵥ chartShiftVector row col z = shift z := by
    let L : (Col I J → K) →ₗ[K] (Col I J → K) :=
      { toFun := cross row col z Finset.univ
        map_add' := by intro v w; funext t; cases t <;> simp [cross] <;> ring
        map_smul' := by intro a w; funext t; cases t <;> simp [cross] <;> ring }
    have he : crossMatrix row col z Finset.univ = LinearMap.toMatrix' L := by
      ext s t
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [he,LinearMap.toMatrix'_mulVec]
    funext t
    change cross row col z Finset.univ (chartShiftVector row col z) t = _
    cases t <;> simp [cross,chartShiftVector,chartArgument,shift] <;> ring
  rw [hv]
  simp [crossMatrix, Matrix.vecMulVec, Pi.single_apply, eq_comm]

#print axioms chosenCrossShift
end
end Q484.HeightGrid
