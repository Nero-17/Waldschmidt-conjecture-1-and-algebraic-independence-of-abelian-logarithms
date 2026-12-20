import Q484.Crystal.ExceptionFourFixed
import Q484.Crystal.ExceptionFourMultiplicity

namespace Q484.Crystal
variable {E K : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Algebra E K]
    {ι J T C γ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype T]
    {V : Type} [AddCommGroup V] [Module E V]

/-- The common coefficients and independent kernel directions give
rationally independent multiplicity rows, even for a zero target. -/
theorem exceptionFourMultiplicityFixed (P : (ι → E) →ₗ[E] V)
    (c : J ⊕ T → K) (hc : LinearIndependent E c)
    (x : C → J → ι → E) (u : C → T → ι → E)
    (span : LinearMap.ker P ≤ Submodule.span E (Set.range fun z : C × T => u z.1 z.2))
    (σ : γ → E ≃+* E) (A : γ → V →+ V)
    (hA : ∀ s (a : E) v, A s (a • v) = σ s a • A s v)
    (hP : ∀ s i, A s (P (Pi.single i 1)) = P (Pi.single i 1))
    (hmin : ∀ W : Submodule E V, (∀ a j, P (x a j) ∈ W) →
      (∀ s v, v ∈ W → A s v ∈ W) → LinearMap.range P ≤ W) :
    LinearIndependent ℚ (fun i a => exceptionFourMultiplicityMix c x u a i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  let r : (ι → E) →ₗ[E] E := ∑ j, (b j : E) • LinearMap.proj j
  have val (j : ι) : r (Pi.single j 1) = (b j : E) := by
    simp [r, LinearMap.sum_apply, Pi.single_apply]
  have hz (a : C) :
      (∑ j, r (Pi.single j 1) • exceptionFourMultiplicityMix c x u a j) = 0 := by
    have ha := congrFun hb a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at ha
    simpa only [val, Algebra.smul_def, map_ratCast, algebraMap.coe_ratCast] using ha
  obtain ⟨hker,hx⟩ := exceptionFourMultiplicityElim P c hc x u span r hz
  have hr := exceptionFourFixedMinimal P r (fun z : C × J => x z.1 z.2) σ A hA hP
    (fun j => ⟨b j,val j⟩) (fun W h => hmin W (fun a j => h (a,j))) hker hx
  have hi := val i
  rw [hr, LinearMap.zero_apply] at hi
  exact_mod_cast hi.symm

#print axioms exceptionFourMultiplicityFixed
end Q484.Crystal
