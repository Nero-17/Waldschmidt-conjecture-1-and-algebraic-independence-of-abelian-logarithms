import Mathlib

namespace Q484.Crystal
open Module
variable {E K : Type} [Field E] [Field K] [Algebra E K]
    {ι J T C : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype T]
    {V : Type} [AddCommGroup V] [Module E V]

theorem exceptionFourMultiplicityWeights (E K I : Type) [Field E] [Field K]
    [Algebra E K] [Fintype I] (size : Fintype.card I ≤ finrank E K) :
    ∃ c : I → K, LinearIndependent E c := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank size
  exact ⟨v ∘ Fintype.equivFin I, hv.comp _ (Fintype.equivFin I).injective⟩

/-- The same weights work in every type. Unused kernel columns are zero. -/
noncomputable def exceptionFourMultiplicityMix (c : J ⊕ T → K)
    (x : C → J → ι → E) (u : C → T → ι → E) (a : C) (i : ι) : K :=
  ∑ j : J ⊕ T, (Sum.elim (x a) (u a) j i) • c j

theorem exceptionFourMultiplicityRead (c : J ⊕ T → K)
    (x : C → J → ι → E) (u : C → T → ι → E)
    (r : (ι → E) →ₗ[E] E) (a : C) :
    (∑ i, r (Pi.single i 1) • exceptionFourMultiplicityMix c x u a i) =
      ∑ j : J ⊕ T, r (Sum.elim (x a) (u a) j) • c j := by
  unfold exceptionFourMultiplicityMix
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let v := Sum.elim (x a) (u a) j
  have hv : (∑ i, v i • (Pi.single i 1 : ι → E)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hr : r v = ∑ i, v i * r (Pi.single i 1) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg r hv.symm
  change (∑ i, r (Pi.single i 1) • v i • c j) = r v • c j
  rw [hr, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

theorem exceptionFourMultiplicityElim (P : (ι → E) →ₗ[E] V)
    (c : J ⊕ T → K) (hc : LinearIndependent E c)
    (x : C → J → ι → E) (u : C → T → ι → E)
    (span : LinearMap.ker P ≤ Submodule.span E (Set.range fun z : C × T => u z.1 z.2))
    (r : (ι → E) →ₗ[E] E)
    (h : ∀ a, (∑ i, r (Pi.single i 1) • exceptionFourMultiplicityMix c x u a i) = 0) :
    (∀ y, P y = 0 → r y = 0) ∧ ∀ z : C × J, r (x z.1 z.2) = 0 := by
  have kill (a : C) (j : J ⊕ T) : r (Sum.elim (x a) (u a) j) = 0 :=
    Fintype.linearIndependent_iff.mp hc (fun t => r (Sum.elim (x a) (u a) t))
      ((exceptionFourMultiplicityRead c x u r a).symm.trans (h a)) j
  have le : LinearMap.ker P ≤ LinearMap.ker r := by
    apply span.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact kill z.1 (.inr z.2)
  exact ⟨fun _ hy => le hy, fun z => kill z.1 (.inl z.2)⟩

theorem exceptionFourMultiplicityImage (c : J ⊕ T → K)
    (x : C → J → ι → E) (u : C → T → ι → E)
    (r : (ι → E) →ₗ[E] E) (hu : ∀ a t, r (u a t) = 0) (a : C) :
    (∑ i, r (Pi.single i 1) • exceptionFourMultiplicityMix c x u a i) =
      ∑ j, r (x a j) • c (.inl j) := by
  rw [exceptionFourMultiplicityRead, Fintype.sum_sum_type]
  simp [hu]

#print axioms exceptionFourMultiplicityWeights
#print axioms exceptionFourMultiplicityRead
#print axioms exceptionFourMultiplicityElim
#print axioms exceptionFourMultiplicityImage
end Q484.Crystal
