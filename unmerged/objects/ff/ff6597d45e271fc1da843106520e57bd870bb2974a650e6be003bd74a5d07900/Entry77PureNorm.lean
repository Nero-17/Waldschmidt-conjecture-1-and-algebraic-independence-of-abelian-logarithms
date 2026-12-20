import Q484.Readout.Functional
import Q484.JointCrystal.JetSample

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Readout

theorem entry77PureNorm (I J K : Type) [NormedField K] (k : ℕ)
    (w : Fin k → Col I J) :
    ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w‖ ≤ 1 := by
  unfold pureCoordinates
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  cases w i <;> simp [Q484.JointCrystal.jetDirection, Matrix.one_apply] <;> split <;> simp

#print axioms entry77PureNorm
end Q484.Katz
