import JUTreeSpan
import Mathlib.LinearAlgebra.FreeModule.PID

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Z]

theorem period_kernel_free (q : V →+ Z) [Module.Finite ℤ q.ker] :
    Module.Free ℤ q.ker := by
  first
  | infer_instance
  | exact Module.free_of_finite_type_torsion_free

theorem finite_period_two_point (q : V →+ Z) [Module.Finite ℤ q.ker]
    [Nontrivial q.ker] : ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  classical
  letI := period_kernel_free q
  let basis := Module.Free.chooseBasis ℤ q.ker
  obtain ⟨x, hx⟩ := exists_ne (0 : q.ker)
  have h : ∃ i, basis.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply basis.repr.injective
    ext i
    simp [h i]
  obtain ⟨i, _⟩ := h
  exact lattice_two_point q basis i

theorem finite_period_two_point_of_span [Module ℝ V] [Nontrivial V]
    (q : V →+ Z) [Module.Finite ℤ q.ker]
    (h : Submodule.span ℝ (q.ker : Set V) = ⊤) :
    ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  letI := ker_nontrivial_of_span_eq_top q h
  exact finite_period_two_point q

end Q484.Curve
