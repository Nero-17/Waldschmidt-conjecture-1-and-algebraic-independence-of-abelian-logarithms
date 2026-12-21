import Q484.Readout.Functional
import Q484.JointCrystal.JetSample

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Readout

theorem entry77PureNorm (I J K : Type) [NormedField K] (k : ℕ)
    (w : Fin k → Col I J) :
    ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w‖ ≤ 1 := by
  unfold pureCoordinates
  rw [norm_prod]
  have h (i : Fin k) : ‖Q484.JointCrystal.jetDirection I J K (w i)‖ ≤ 1 := by
    cases w i <;> simp [Q484.JointCrystal.jetDirection, Matrix.one_apply] <;> split <;> simp
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (h i)

#print axioms entry77PureNorm
end Q484.Katz
