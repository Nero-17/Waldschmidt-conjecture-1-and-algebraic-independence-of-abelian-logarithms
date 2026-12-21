import Q484.Crystal.ExceptionNeroEvenProducts

namespace Q484.Crystal
variable {K I : Type} [Field K] [Fintype I]

noncomputable def neroGateSpan (M : I → ℕ) (F : (I → NeroSL K) → K) :
    Submodule K ((I → NeroSL K) → K) :=
  Submodule.span K {f | ∃ (A : I → NeroSL K) (G : (I → NeroSL K) → K),
    G ∈ neroEvenProducts K M ∧ f = neroRightTranslate A (F * G)}

theorem exceptionNeroGateStable (M : I → ℕ) (F : (I → NeroSL K) → K) :
    ∀ A f, f ∈ neroGateSpan M F → neroRightTranslate A f ∈ neroGateSpan M F := by
  intro A f hf
  let T : ((I → NeroSL K) → K) →ₗ[K] ((I → NeroSL K) → K) :=
    { toFun := neroRightTranslate A
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices h : neroGateSpan M F ≤ (neroGateSpan M F).comap T from h hf
  apply Submodule.span_le.mpr
  rintro _ ⟨B, G, hG, rfl⟩
  change neroRightTranslate A (neroRightTranslate B (F * G)) ∈ neroGateSpan M F
  apply Submodule.subset_span
  refine ⟨fun i => ⟨(A i).val * (B i).val, by
    rw [Matrix.det_mul, (A i).property, (B i).property, one_mul]⟩, G, hG, ?_⟩
  funext x
  unfold neroRightTranslate
  apply congrArg (F * G)
  funext i
  apply Subtype.ext
  exact Matrix.mul_assoc _ _ _

theorem exceptionNeroGateStart (M : I → ℕ) (F : (I → NeroSL K) → K) :
    ∀ G ∈ neroEvenProducts K M, F * G ∈ neroGateSpan M F := by
  intro G hG
  apply Submodule.subset_span
  refine ⟨fun _ => ⟨1, Matrix.det_one⟩, G, hG, ?_⟩
  funext x
  unfold neroRightTranslate
  apply congrArg (F * G)
  funext i
  apply Subtype.ext
  exact (Matrix.mul_one _).symm

#print axioms exceptionNeroGateStable
#print axioms exceptionNeroGateStart
end Q484.Crystal
