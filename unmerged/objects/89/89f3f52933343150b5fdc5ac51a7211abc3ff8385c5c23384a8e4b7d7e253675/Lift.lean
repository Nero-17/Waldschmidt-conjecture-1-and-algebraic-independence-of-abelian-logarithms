import Q484.SignedFull.MordellIndex

namespace Q484.Signed
open Module
open scoped TensorProduct
variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

theorem mordell_lift_independent
    (b : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (u : Fin (finrank ℤ G) → G)
    (hu : ∀ i, (Submodule.torsion ℤ G).mkQ (u i) = b i) :
    LinearIndependent ℤ (fun i => u (finCongr (mordell_finrank G) i)) := by
  apply LinearIndependent.of_comp (Submodule.torsion ℤ G).mkQ
  simpa only [Function.comp_def,hu] using
    b.linearIndependent.comp (finCongr (mordell_finrank G)) (finCongr (mordell_finrank G)).injective

theorem mordell_free_lifts :
    ∃ (b : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
      (u : Fin (finrank ℤ G) → G),
      (∀ i, (Submodule.torsion ℤ G).mkQ (u i) = b i) ∧
      LinearIndependent ℤ (fun i => u (finCongr (mordell_finrank G) i)) ∧
      (Submodule.span ℤ (Set.range u)).toAddSubgroup.index = Nat.card (Submodule.torsion ℤ G) := by
  let e := LinearEquiv.ofBijective _ (mordell_quotient_bijective G)
  have eq : finrank ℤ (G ⧸ Submodule.torsion ℤ G) = finrank ℤ G :=
    (e.finrank_eq.trans Module.finrank_baseChange).symm.trans (mordell_finrank G)
  let b := (Module.finBasis ℤ (G ⧸ Submodule.torsion ℤ G)).reindex (finCongr eq)
  choose u hu using fun i => (Submodule.torsion ℤ G).mkQ_surjective (b i)
  exact ⟨b,u,hu,mordell_lift_independent G b u hu,(mordell_index G b u hu).2⟩

#print axioms mordell_free_lifts
end Q484.Signed
