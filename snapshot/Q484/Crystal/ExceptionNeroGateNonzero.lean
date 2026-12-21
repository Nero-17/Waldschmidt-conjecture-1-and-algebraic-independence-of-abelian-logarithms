import Q484.Crystal.ExceptionNeroGateWeights

namespace Q484.Crystal
open scoped Classical
variable {L J D X : Type} [Field L] [Algebra L ℂ] [Fintype J]

theorem exceptionNeroGateNonzeroReadout [NumberField L] [Fintype D]
    (T : (D → L) →ₗ[L] (X → L)) (F : X → L) (V : J → D → L)
    (G : J → X → L) (mul : ∀ j, T (V j) = F * G j) (unit : ∃ j, G j = 1)
    (x : X) (hx : F x ≠ 0) (β : J → ℂ) (ind : LinearIndependent L β) :
    (∑ d, algebraMap L ℂ (T (Pi.single d 1) x) * exceptionNeroWeighted V β d) ≠ 0 := by
  obtain ⟨j,hj⟩ := unit
  exact exceptionNeroGateNonzero T F V ⟨j, by rw [mul j,hj,mul_one]⟩ x hx β ind

theorem exceptionNeroGateNonzeroMove
    (ι : (D → L) →ₗ[L] (D → ℂ))
    (A : (D → ℂ) →ₗ[ℂ] (X → ℂ)) (a : (D → L) →ₗ[L] (X → L))
    (coh : ∀ v i, A (ι v) i = algebraMap L ℂ (a v i))
    (V : J → D → L) (F : X → L) (G : J → X → L)
    (mul : ∀ j, a (V j) = F * G j) (unit : ∃ j, G j = 1)
    (x : X) (hx : F x ≠ 0) (β : J → ℂ) (ind : LinearIndependent L β) :
    A (∑ j, β j • ι (V j)) x ≠ 0 := by
  obtain ⟨j,hj⟩ := unit
  intro hz
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, coh, smul_eq_mul] at hz
  have kill : ∑ r, a (V r) x • β r = 0 := by
    simp only [Algebra.smul_def]
    exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans hz
  have he := Fintype.linearIndependent_iff.mp ind (fun r => a (V r) x) kill j
  rw [mul j,hj,mul_one] at he
  exact hx he

#print axioms exceptionNeroGateNonzeroReadout
#print axioms exceptionNeroGateNonzeroMove
end Q484.Crystal
