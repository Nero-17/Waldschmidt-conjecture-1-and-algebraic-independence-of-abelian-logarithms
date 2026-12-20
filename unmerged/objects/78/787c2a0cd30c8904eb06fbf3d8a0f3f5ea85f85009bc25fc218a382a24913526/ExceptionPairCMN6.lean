import Q484.JointCrystal.CMReferenceAF
namespace Q484.Crystal
open Q484.JointCrystal
variable {K ι : Type} [Field K] (k : Type) [Field k] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
theorem exceptionPairCMN6 (A : ι → M₂) {D : Type} [Ring D] (ρ : D →+* M₂)
    (E : Subring D) (j : D) (basis : ι → D)
    (generated : ∀ d, basis d ∈ Subring.closure (insert j (E : Set D)))
    (realize : ∀ d, A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    {a b q : K} (hab : a ≠ b)
    (swap : ρ j * !![a, 0; 0, b] = !![b, 0; 0, a] * ρ j)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0)
    (square : ρ (j * j) = q • (1 : M₂)) :
    ∃ c : K, ∀ d i j, A d i j ∈ IntermediateField.adjoin k {c} := by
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
  have gen : ∀ d, A d ∈ S := by
    intro d
    rw [realize d]
    exact incl (generated d)
  refine ⟨ρ j 0 1, ?_⟩
  simpa only [bot_sup_eq] using cmReferenceGenerator (⊥ : IntermediateField k K)
    (ρ j) hab swap hq hn (by rw [← map_mul, square]) A gen

#print axioms exceptionPairCMN6
end Q484.Crystal
