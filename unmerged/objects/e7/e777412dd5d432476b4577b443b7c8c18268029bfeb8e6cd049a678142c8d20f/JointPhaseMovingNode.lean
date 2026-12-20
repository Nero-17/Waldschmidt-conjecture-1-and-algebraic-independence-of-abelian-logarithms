import Q484.JointCrystal.Comparison
import Q484.CrystalFull.JointPhaseMoving

namespace Q484.CrystalFull
open Q484.JointCrystal Q484.Crystal Matrix

def jointShearsInt (b : Fin 5 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let U (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, t; 0, 1]
  let L (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; t, 1]
  U (b 0) * L (b 1) * U (b 2) * L (b 3) * U (b 4)

set_option maxHeartbeats 1800000 in
theorem jointShears_cast (b : Fin 5 → ℤ) :
    (jointShearsInt b).map (Int.castRingHom ℂ) = fiveShears (fun i => (b i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jointShearsInt, fiveShears, upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two]

variable {ι κ : Type} {N : ℕ}
def jointNodeMatrix (a : Node ι κ N) : Matrix (Fin 2) (Fin 2) ℤ :=
  jointShearsInt (fun i => (a (.inr i)).val)

theorem jointNode_cast (a : Node ι κ N) :
    (jointNodeMatrix a).map (Int.castRingHom ℂ) = fiveShears (shearAt a) := by
  rw [jointNodeMatrix,jointShears_cast]
  simp only [Int.cast_natCast]
  rfl

theorem jointNode_unit (a : Node ι κ N) :
    IsUnit ((jointNodeMatrix a).map (Int.castRingHom ℂ)).det := by
  rw [jointNode_cast,fiveShears_det]
  exact isUnit_one

theorem jointNode_direction (a : Node ι κ N) :
    ∃ W : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
      (∀ z, W z = fiveShears (shearAt a) *ᵥ z) ∧
      ∀ i, W (Pi.single i 1) = ∑ j, jointNodeMatrix a j i • (Pi.single j 1 : Fin 2 → ℂ) := by
  simpa only [jointNode_cast] using joint_matrix_equiv (jointNodeMatrix a) (jointNode_unit a)

end Q484.CrystalFull
