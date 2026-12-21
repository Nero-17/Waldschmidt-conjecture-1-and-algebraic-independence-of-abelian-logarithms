import JUTreeSpan
import Q484.Main.StageLattice

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [rat : Module ℚ V] [AddCommGroup Z]

include rat in
theorem period_kernel_torsion_free (q : V →+ Z) :
    Module.IsTorsionFree ℤ q.ker := by
  constructor
  intro a ha x y h
  have ha0 : a ≠ 0 := by
    intro he
    have h10 : (1 : ℤ) = 0 := ha.left (by rw [he, zero_mul, zero_mul])
    exact one_ne_zero h10
  have hn : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have he : (a : ℚ) • (x : V) = (a : ℚ) • (y : V) := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact congrArg (fun t : q.ker => (t : V)) h
  apply Subtype.ext
  have hc := congrArg (fun t : V => (a : ℚ)⁻¹ • t) he
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hc

theorem period_kernel_free (q : V →+ Z) [Module.Finite ℤ q.ker] :
    Module.Free ℤ q.ker := by
  letI := period_kernel_torsion_free q
  exact Module.free_of_finite_type_torsion_free'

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
