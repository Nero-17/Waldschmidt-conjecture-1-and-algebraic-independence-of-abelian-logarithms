import Q484.Mixed.ClosureField

namespace Q484.Crystal.NeroFirstCopy
noncomputable section

variable {L C : Type*} [Field L] [NormedField C] (τ : L →+* C)

def fixedUniqueClosure : Subfield C :=
  let image : Subfield C :=
    { carrier := Set.range τ
      zero_mem' := ⟨0, map_zero τ⟩
      one_mem' := ⟨1, map_one τ⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add τ x y⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, map_mul τ x y⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-x, map_neg τ x⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, map_inv₀ τ x⟩ }
  image.topologicalClosure

theorem fixedUniqueClosure_carrier :
    (fixedUniqueClosure τ : Set C) = closure (Set.range τ) := rfl

theorem fixedUniqueClosure_complete [CompleteSpace C] :
    CompleteSpace (fixedUniqueClosure τ) := by
  have h : IsClosed (fixedUniqueClosure τ : Set C) := by
    rw [fixedUniqueClosure_carrier]
    exact isClosed_closure
  exact h.isComplete.completeSpace_coe

def fixedUniqueClosureMap : L →+* fixedUniqueClosure τ where
  toFun x := ⟨τ x, show τ x ∈ closure (Set.range τ) from subset_closure ⟨x, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero τ)
  map_one' := Subtype.ext (map_one τ)
  map_add' x y := Subtype.ext (map_add τ x y)
  map_mul' x y := Subtype.ext (map_mul τ x y)

@[simp] theorem fixedUniqueClosureMap_apply (x : L) :
    (fixedUniqueClosureMap τ x : C) = τ x := rfl

theorem fixedUniqueClosureMap_comp :
    (fixedUniqueClosure τ).subtype.comp (fixedUniqueClosureMap τ) = τ :=
  RingHom.ext fun _ => rfl

theorem fixedUniqueClosureMap_dense : DenseRange (fixedUniqueClosureMap τ) := by
  intro y
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hy : (y : C) ∈ closure (Set.range τ) := y.property
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hy ε hε
  exact ⟨fixedUniqueClosureMap τ x, ⟨x, rfl⟩, hx⟩

end
end Q484.Crystal.NeroFirstCopy
