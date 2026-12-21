import Q484.JointCrystal.CMReferenceFrame

namespace Q484.Crystal
open Q484.JointCrystal
variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Push generation in the endomorphism ring of the common fibre through
its matrix realization. Only the quadratic subring needs entrywise descent. -/
theorem exceptionGenerator {M : α → ι → M₂} {s : Finset α}
    (f : CMFrame k M s) {D : Type} [Ring D] (ρ : D →+* M₂)
    (E : Subring D) (j : D) (basis : ι → D)
    (generated : ∀ d, basis d ∈ Subring.closure (insert j (E : Set D)))
    (realize : ∀ d, f.A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    {a b q : K} (hab : a ≠ b)
    (swap : ρ j * !![a, 0; 0, b] = !![b, 0; 0, a] * ρ j)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0)
    (square : ρ (j * j) = q • (1 : M₂)) : f.generator := by
  refine ⟨ρ j, a, b, q, hab, swap, hq, hn, by rw [← map_mul, square], ?_⟩
  let S := Subring.closure (insert (ρ j)
    (cmMatrices (⊥ : IntermediateField k K).toSubfield : Set M₂))
  have incl : Subring.closure (insert j (E : Set D)) ≤ S.comap ρ := by
    apply Subring.closure_le.mpr
    intro x hx
    change ρ x ∈ S
    apply Subring.subset_closure
    rcases hx with rfl | h
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (descend x h)
  intro d
  rw [realize d]
  exact incl (generated d)

#print axioms exceptionGenerator
end Q484.Crystal
