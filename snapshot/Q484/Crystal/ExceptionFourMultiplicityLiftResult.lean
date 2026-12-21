import Q484.Crystal.ExceptionFourMultiplicityLift
import Q484.Crystal.ExceptionFourMultiplicityFixed

namespace Q484.Crystal
open Module
variable {E : Type} [Field E] [CharZero E] [Algebra E ℂ] [Algebra.IsAlgebraic ℚ E]
    {ι J T C γ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype T] [Nonempty C]
    {V : Type} [AddCommGroup V] [Module E V]

/-- With the common multiplier coefficients fixed, construct each physical
matrix over algebraic numbers and test its readout against every dual row. -/
theorem exceptionFourMultiplicityLiftResult (P : (ι → E) →ₗ[E] V)
    (v : C → J → V) (hv : ∀ a j, v a j ∈ LinearMap.range P)
    (slot : C × Fin (finrank E (LinearMap.ker P)) ↪ T)
    (c : J ⊕ T → ℂ) (hc : LinearIndependent E c) (alg : ∀ z, IsAlgebraic ℚ (c z))
    (σ : γ → E ≃+* E) (A : γ → V →+ V)
    (hA : ∀ s (a : E) w, A s (a • w) = σ s a • A s w)
    (hP : ∀ s i, A s (P (Pi.single i 1)) = P (Pi.single i 1))
    (hmin : ∀ W : Submodule E V, (∀ a j, v a j ∈ W) →
      (∀ s w, w ∈ W → A s w ∈ W) → LinearMap.range P ≤ W) :
    ∃ H : ι → C → ℂ, LinearIndependent ℚ H ∧ (∀ i a, IsAlgebraic ℚ (H i a)) ∧
      ∀ (d : V →ₗ[E] E) (a : C),
        (∑ i, d (P (Pi.single i 1)) • H i a) = ∑ j, d (v a j) • c (.inl j) := by
  obtain ⟨x,u,hx,hu,span⟩ := exceptionFourMultiplicityLift P v hv slot
  refine ⟨fun i a => exceptionFourMultiplicityMix c x u a i,
    exceptionFourMultiplicityFixed P c hc x u span σ A hA hP ?_, ?_, ?_⟩
  · intro W h
    exact hmin W (fun a j => hx a j ▸ h a j)
  · intro i a
    apply mem_algebraicClosure_iff.mp
    unfold exceptionFourMultiplicityMix
    apply (algebraicClosure ℚ ℂ).sum_mem
    intro j _
    rw [Algebra.smul_def]
    apply (algebraicClosure ℚ ℂ).mul_mem _ (mem_algebraicClosure_iff.mpr (alg j))
    apply mem_algebraicClosure_iff.mpr
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Sum.elim (x a) (u a) j i)).algHom
      (IsScalarTower.toAlgHom ℚ E ℂ)
  · intro d a
    have h := exceptionFourMultiplicityImage c x u (d.comp P)
      (fun b t => by rw [LinearMap.comp_apply, hu, map_zero]) a
    simpa only [LinearMap.comp_apply, hx] using h

#print axioms exceptionFourMultiplicityLiftResult
end Q484.Crystal
