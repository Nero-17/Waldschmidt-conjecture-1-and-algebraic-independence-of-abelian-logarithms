import Q484.SignedFull.MordellIndex

namespace Q484.Signed
open Module
open scoped TensorProduct

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

theorem mordell_basis_lifts :
    ∃ base : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G),
    ∃ points : Fin (finrank ℤ G) → G,
      ∀ i, (Submodule.torsion ℤ G).mkQ (points i) = base i := by
  let e := LinearEquiv.ofBijective _ (mordell_quotient_bijective G)
  have h : finrank ℤ (G ⧸ Submodule.torsion ℤ G) = finrank ℤ G :=
    Module.finrank_baseChange.symm.trans (e.finrank_eq.symm.trans (mordell_finrank G))
  let base := (Module.finBasis ℤ (G ⧸ Submodule.torsion ℤ G)).reindex (finCongr h)
  choose points lifted using fun i => (Submodule.torsion ℤ G).mkQ_surjective (base i)
  exact ⟨base, points, lifted⟩

variable (base : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
  (points : Fin (finrank ℤ G) → G)
  (lifted : ∀ i, (Submodule.torsion ℤ G).mkQ (points i) = base i)

include lifted in
theorem mordell_ordered_basis :
    ∃ b : Basis (Fin (finrank ℤ G)) ℚ (ℚ ⊗[ℤ] G),
      (∀ i, b i = (1 : ℚ) ⊗ₜ[ℤ] points i) ∧
      (∀ j, (mordell_basis G base points lifted).choose j =
        b (finCongr (mordell_finrank G) j)) := by
  let e := finCongr (mordell_finrank G)
  refine ⟨(mordell_basis G base points lifted).choose.reindex e, ?_, ?_⟩
  · intro i
    rw [Basis.reindex_apply, (mordell_basis G base points lifted).choose_spec]
    change (1 : ℚ) ⊗ₜ[ℤ] points (e (e.symm i)) = _
    rw [e.apply_symm_apply]
  · intro j
    rw [Basis.reindex_apply]
    change _ = (mordell_basis G base points lifted).choose (e.symm (e j))
    rw [e.symm_apply_apply]

include lifted in
theorem mordell_ordered_spec :
    LinearIndependent ℚ (fun i => (1 : ℚ) ⊗ₜ[ℤ] points i) ∧
    IsCompl (Submodule.span ℤ (Set.range points)) (Submodule.torsion ℤ G) ∧
    (Submodule.span ℤ (Set.range points)).toAddSubgroup.index =
      Nat.card (Submodule.torsion ℤ G) := by
  obtain ⟨b, hb, _⟩ := mordell_ordered_basis G base points lifted
  exact ⟨(funext hb) ▸ b.linearIndependent, mordell_index G base points lifted⟩

#print axioms mordell_basis_lifts
#print axioms mordell_ordered_basis
#print axioms mordell_ordered_spec
end Q484.Signed
