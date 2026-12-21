import N5RectStack

namespace Q484.Tensor

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

variable {ι κ : Type*}

theorem rectStackSpan_le_ker
    (A : ι → E →ₗ[R] F) (B : κ → E →ₗ[R] G) (s : Set E)
    (hA : ∀ x ∈ s, ∀ i, A i x = 0) (hB : ∀ x ∈ s, ∀ j, B j x = 0) :
    Submodule.span R s ≤ LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) := by
  refine Submodule.span_le.mpr ?_
  intro x hx
  exact (rectStackStations A B x).mpr ⟨hA x hx, hB x hx⟩

theorem rectStackSpan_factor
    (A : ι → E →ₗ[R] F) (B : κ → E →ₗ[R] G) (s : Set E)
    (hA : ∀ x ∈ s, ∀ i, A i x = 0) (hB : ∀ x ∈ s, ∀ j, B j x = 0) :
    ∃ f : (E ⧸ Submodule.span R s) →ₗ[R] ((ι → F) × (κ → G)),
      f.comp (Submodule.span R s).mkQ = (LinearMap.pi A).prod (LinearMap.pi B) ∧
      ∀ x, f ((Submodule.span R s).mkQ x) = ((fun i => A i x), (fun j => B j x)) := by
  refine ⟨(Submodule.span R s).liftQ ((LinearMap.pi A).prod (LinearMap.pi B))
    (rectStackSpan_le_ker A B s hA hB), ?_, fun _ => rfl⟩
  apply LinearMap.ext
  intro x
  rfl

end Q484.Tensor
