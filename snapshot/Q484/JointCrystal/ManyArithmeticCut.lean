import Q484.JointCrystal.ManyArithmeticPolynomial
import Q484.Criterion.SectionSpan
import Q484.General.Section

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Readout Q484.Stopping Q484.Criterion
variable {σ : Type} [Fintype σ] [DecidableEq σ] {h : ℕ}

theorem manyArithmetic_clear (c : Words σ h → ℚ) :
    ∃ (g : Words σ h → ℤ) (m : ℕ), 0 < m ∧
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ x, integralForm K g x = (m : K) * rationalFunctional K c x) ∧
      ∀ F : Set (Words σ h → ℤ), equationSpace K (insert g F) =
        equationSpace K F ⊓ LinearMap.ker (rationalFunctional K c) := by
  classical
  obtain ⟨g,m,hm,he⟩ := clear_rational_functional (rationalFunctional ℚ c)
  refine ⟨g,m,hm,?_⟩
  intro K _ _
  have hc (i : Words σ h) : (g i : K) = (m : K) * (c i : K) := by
    have e : (g i : ℚ) = (m : ℚ) * c i := by
      simpa [integralForm_apply, rationalFunctional, Pi.single_apply, nsmul_eq_mul] using
        he (Pi.single i 1)
    exact_mod_cast e
  have eq (x : Words σ h → K) :
      integralForm K g x = (m : K) * rationalFunctional K c x := by
    rw [integralForm_apply]
    change _ = (m : K) * ∑ i, (c i : K) * x i
    simp only [hc, mul_assoc, Finset.mul_sum]
  refine ⟨eq,fun F => ?_⟩
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff, Set.forall_mem_insert,
    eq, mul_eq_zero, Nat.cast_eq_zero, hm.ne', false_or]
  exact and_comm

end Q484.JointCrystal
