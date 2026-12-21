import Q484.HeightFull.MarkedAlphaParamFrame

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Q484.Crystal
noncomputable section

def chosenFrameIndex (I : Type) [Fintype I] [LinearOrder I] :
    Fin (Fintype.card (I × Fin 2)) ⊕ PairIndex I → Option (MarkIndex I (PairIndex I)) :=
  frameAlphaIndex (Fintype.equivFin (I × Fin 2)).symm.toEmbedding
    (Function.Embedding.refl (PairIndex I))

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [CharZero K]

theorem chosen_frame_alpha (factor : ℕ) (hf : factor ≠ 0)
    (Γ : Fin (Fintype.card (I × Fin 2)) ⊕ PairIndex I → K) :
    ∃ x₀ : MarkParam I (PairIndex I) → K,
      Γ = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        factor x₀ ∘ chosenFrameIndex I :=
  frameAlphaParam (Fintype.equivFin (I × Fin 2)).symm.toEmbedding
    (Function.Embedding.refl (PairIndex I)) _ _ factor (Nat.cast_ne_zero.mpr hf) Γ

theorem chosen_frame_alpha_map (factor : ℕ) (hf : factor ≠ 0)
    (Γ : Fin (Fintype.card (I × Fin 2)) ⊕ PairIndex I → K) :
    ∃ x₀ : MarkParam I (PairIndex I) → K, ∀ {L : Type} [CommRing L] (φ : K →+* L),
      φ ∘ Γ = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        factor (φ ∘ x₀) ∘ chosenFrameIndex I := by
  obtain ⟨x₀,h⟩ := chosen_frame_alpha factor hf Γ
  refine ⟨x₀,?_⟩
  intro L _ φ
  rw [h]
  funext j
  exact chartArgument_map φ _ _ _ _ _

#print axioms chosen_frame_alpha
#print axioms chosen_frame_alpha_map
end
end Q484.HeightGrid
