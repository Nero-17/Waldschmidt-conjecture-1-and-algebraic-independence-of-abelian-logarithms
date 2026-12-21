import JUTreeSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

namespace Q484.Curve

theorem lattice_two_point_of_positive_finrank {V Z : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Module ℚ V]
    [AddCommGroup Z] (q : V →+ Z) [Module.Free ℤ q.ker]
    (hd : 0 < Module.finrank ℝ V)
    (h : Submodule.span ℝ (q.ker : Set V) = ⊤) :
    ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  letI : Nontrivial V := Module.finrank_pos_iff.mp hd
  exact lattice_two_point_of_span_eq_top q h (Module.Free.chooseBasis ℤ q.ker)

end Q484.Curve
