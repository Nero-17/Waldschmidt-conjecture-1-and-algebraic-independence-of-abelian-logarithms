import Q484.Projection.SymmetricHeight

namespace Q484.AddChange
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem heightJointField {K F G : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Field G] [NumberField G] [Algebra K F] [Algebra K G]
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : G →ₐ[K] AlgebraicClosure K) :
    ∃ (T : Type) (_ : Field T) (_ : NumberField T) (_ : Algebra K T)
      (f : F →ₐ[K] T) (g : G →ₐ[K] T), ∀ x y, σ x = τ y → f x = g y := by
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  letI : FiniteDimensional K G := Module.Finite.of_restrictScalars_finite ℚ K G
  letI : FiniteDimensional K σ.fieldRange :=
    Module.Finite.of_surjective
      (σ.codRestrict σ.fieldRange.toSubalgebra (fun x => ⟨x, rfl⟩)).toLinearMap
      (by
        intro z
        obtain ⟨x, hx⟩ := z.property
        exact ⟨x, Subtype.ext hx⟩)
  letI : FiniteDimensional K τ.fieldRange :=
    Module.Finite.of_surjective
      (τ.codRestrict τ.fieldRange.toSubalgebra (fun x => ⟨x, rfl⟩)).toLinearMap
      (by
        intro z
        obtain ⟨x, hx⟩ := z.property
        exact ⟨x, Subtype.ext hx⟩)
  let T := σ.fieldRange ⊔ τ.fieldRange
  letI : FiniteDimensional K T :=
    by unfold T; infer_instance
  letI : NumberField T := NumberField.of_module_finite K T
  let f : F →ₐ[K] T := σ.codRestrict T.toSubalgebra (fun x => (show σ.fieldRange ≤ T from le_sup_left)
    (show σ x ∈ σ.fieldRange from ⟨x, rfl⟩))
  let g : G →ₐ[K] T := τ.codRestrict T.toSubalgebra (fun y => (show τ.fieldRange ≤ T from le_sup_right)
    (show τ y ∈ τ.fieldRange from ⟨y, rfl⟩))
  refine ⟨T, inferInstance, inferInstance, inferInstance, f, g, ?_⟩
  intro x y h
  exact Subtype.ext h

end Q484.AddChange

