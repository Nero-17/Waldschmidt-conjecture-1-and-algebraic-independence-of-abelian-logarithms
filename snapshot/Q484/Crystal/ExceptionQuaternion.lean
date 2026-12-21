import Q484.Crystal.ExceptionGenerator

namespace Q484.Crystal
open Q484.JointCrystal
variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionQuaternion {M : α → ι → M₂} {s : Finset α}
    (f : CMFrame k M s) {D : Type} [Ring D] (ρ : D →+* M₂)
    (E : Subring D) (j : D) (basis : ι → D)
    (split : ∀ z : D, ∃ x ∈ E, ∃ y ∈ E, z = x + y * j)
    (realize : ∀ d, f.A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    (u v : D) (relation : j * u = v * j)
    {a b : K} (hab : a ≠ b)
    (diag : ρ u = !![a, 0; 0, b]) (conj : ρ v = !![b, 0; 0, a])
    (center : D) (q : k) (hn : q ≠ 0)
    (square : j * j = center)
    (scalar : ρ center = algebraMap k K q • (1 : M₂)) : f.generator := by
  have generated (d : ι) : basis d ∈ Subring.closure (insert j (E : Set D)) := by
    obtain ⟨x, hx, y, hy, eq⟩ := split (basis d)
    rw [eq]
    exact Subring.add_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ hx))
      (Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ hy))
        (Subring.subset_closure (Set.mem_insert _ _)))
  refine exceptionGenerator f ρ E j basis generated realize descend hab ?_
    (IntermediateField.algebraMap_mem _ q)
    (fun h => hn ((algebraMap k K).injective (h.trans (map_zero _).symm))) ?_
  · rw [← diag, ← conj, ← map_mul, relation, map_mul]
  · rw [square, scalar]

#print axioms exceptionQuaternion
end Q484.Crystal
