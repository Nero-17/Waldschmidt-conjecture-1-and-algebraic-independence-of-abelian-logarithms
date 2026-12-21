import Q484.Crystal.ExceptionNeroGateTable
import Q484.Crystal.ExceptionNeroWeightTable

namespace Q484.Crystal
open scoped Classical

variable {L J D X : Type} [Field L] [Fintype J] [Fintype D]

/-- At the true point the coefficients may lie in any extension. -/
theorem exceptionNeroGateZero (v : J → D → L) {E : Type} [Field E]
    (τ : L →+* E) (c' : J → E) (a : D → E)
    (h : ∀ j, (∑ d, a d * τ (v j d)) = 0) :
    (∑ d, a d * (∑ j, τ (v j d) * c' j)) = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, h j, zero_mul]

variable [NumberField L] [Algebra L ℂ]

theorem exceptionNeroGateNonzero (T : (D → L) →ₗ[L] (X → L)) (F : X → L)
    (v : J → D → L) (base : ∃ j, T (v j) = F) (x : X) (hx : F x ≠ 0)
    (c : J → ℂ) (hc : LinearIndependent L c) :
    (∑ d, algebraMap L ℂ (T (Pi.single d 1) x) * exceptionNeroWeighted v c d) ≠ 0 := by
  obtain ⟨j,hj⟩ := base
  intro hz
  have h := (exceptionNeroWeightedKill v c hc (fun d => T (Pi.single d 1) x)).mp hz j
  have hv : (∑ d, v j d • (Pi.single d 1 : D → L)) = v j := by
    funext d
    simp [Finset.sum_apply, Pi.single_apply]
  apply hx
  rw [← hj, ← hv, map_sum, Finset.sum_apply]
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using h

theorem exceptionNeroGateWeights (T : (D → L) →ₗ[L] (X → L)) (F : X → L)
    (v : J → D → L) (base : ∃ j, T (v j) = F) (x : X) (hx : F x ≠ 0) :
    ∃ c : J → ℂ, LinearIndependent L c ∧ (∀ j, IsAlgebraic ℚ (c j)) ∧
      (∀ d, IsAlgebraic ℚ (exceptionNeroWeighted v c d)) ∧
      (∑ d, algebraMap L ℂ (T (Pi.single d 1) x) * exceptionNeroWeighted v c d) ≠ 0 ∧
      ∀ (E : Type) [Field E] (τ : L →+* E) (c' : J → E) (a : D → E),
        (∀ j, (∑ d, a d * τ (v j d)) = 0) →
          (∑ d, a d * (∑ j, τ (v j d) * c' j)) = 0 := by
  obtain ⟨c,hc,ha,hd,_⟩ := exceptionNeroWeightTable v
  exact ⟨c,hc,ha,hd,exceptionNeroGateNonzero T F v base x hx c hc,
    fun _ _ τ c' a => exceptionNeroGateZero v τ c' a⟩

#print axioms exceptionNeroGateZero
#print axioms exceptionNeroGateNonzero
#print axioms exceptionNeroGateWeights
end Q484.Crystal
