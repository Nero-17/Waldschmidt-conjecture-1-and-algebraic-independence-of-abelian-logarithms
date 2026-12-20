import Q484.Crystal.DefectField
import Q484.Crystal.DefectConjugate

namespace Q484.Crystal
variable (k : Type) {K α ι κ : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionQuotient (M : α → ι → M₂) (N : α → κ → M₂) (s : Finset α)
    (e : α → ι ≃ κ)
    (A : α → (Matrix (Fin 2) (Fin 2) k)ˣ)
    (h : ∀ x ∈ s, ∀ j, (algebraMap k K).mapMatrix (A x).val * M x j =
      N x (e x j) * (algebraMap k K).mapMatrix (A x).val) :
    periodField k (endoEntries M) s = periodField k (endoEntries N) s := by
  have aux (x : α) (hx : x ∈ s) (j : ι) :=
    Q484.Signed.cmCommon (A x) (A x) (M x j) (N x (e x j)) (h x hx j)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hs, ⟨⟨j,i,l⟩, rfl⟩⟩ := Set.mem_iUnion.mp hx
    have hm := endo_entries_mem k N x (M x j) (e x j) (A x) (A x) (h x hs j) i l
    have hl : IntermediateField.adjoin k (endoEntries N x) ≤ periodField k (endoEntries N) s := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      exact IntermediateField.subset_adjoin k _ (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hs, hy⟩⟩)
    exact hl hm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hs, ⟨⟨j,i,l⟩, rfl⟩⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, rfl⟩ := (e x).surjective j
    have hm : N x (e x a) i l ∈ IntermediateField.adjoin k
        (Set.range fun p : Fin 2 × Fin 2 => N x (e x a) p.1 p.2) :=
      IntermediateField.subset_adjoin k _ ⟨(i,l), rfl⟩
    rw [← aux x hs a] at hm
    have hl : IntermediateField.adjoin k
        (Set.range fun p : Fin 2 × Fin 2 => M x a p.1 p.2) ≤ periodField k (endoEntries M) s := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨p, rfl⟩
      exact IntermediateField.subset_adjoin k _ (Set.mem_iUnion.mpr
        ⟨x, Set.mem_iUnion.mpr ⟨hs, ⟨(a,p), rfl⟩⟩⟩)
    exact hl hm

#print axioms exceptionQuotient
end Q484.Crystal
