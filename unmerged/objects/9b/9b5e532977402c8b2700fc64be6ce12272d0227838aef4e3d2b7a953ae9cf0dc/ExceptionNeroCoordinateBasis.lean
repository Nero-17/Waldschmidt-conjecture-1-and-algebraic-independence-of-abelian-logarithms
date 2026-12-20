import Q484.Crystal.ExceptionNeroCoordinatePreimage

namespace Q484.Crystal

theorem exceptionNeroCoordinateBasis {L K I : Type} [Field L] [Field K]
    [Algebra L K] [Fintype I] (ι : (I → L) →ₗ[L] (I → K))
    (S : Submodule L (I → L)) (W : Submodule K (I → K))
    (hw : Submodule.span K (ι '' (S : Set (I → L))) = W) :
    ∃ (n : ℕ) (v : Fin n → I → K), Submodule.span K (Set.range v) = W ∧
      ∀ i, ∃ x, v i = ι x := by
  classical
  let b := Module.finBasis L S
  let v := fun i => ι (S.subtype (b i))
  refine ⟨Module.finrank L S,v,?_,fun i => ⟨S.subtype (b i),rfl⟩⟩
  rw [← hw]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,(b i).property,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  let z : S := ⟨x,hx⟩
  let U := (Submodule.span K (Set.range v)).restrictScalars L
  change ι (S.subtype z) ∈ U
  have h := congrArg (ι.comp S.subtype) (b.sum_repr z)
  rw [map_sum] at h
  change (ι.comp S.subtype) z ∈ U
  rw [← h]
  apply U.sum_mem
  intro i _
  rw [map_smul]
  apply U.smul_mem
  exact Submodule.subset_span (Set.mem_range_self (f := v) i)

#print axioms exceptionNeroCoordinateBasis
end Q484.Crystal
