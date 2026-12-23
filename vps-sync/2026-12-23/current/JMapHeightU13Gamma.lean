import Q484.Height.Sampling

namespace Q484.Height

theorem u13Gamma {F I J S : Type*} [Field F] [AddCommGroup S] [Module F S]
    (row col : J → I) (n : F) (l : I → F × F) (χ : I → F) (g : J → F)
    (D : SampleSpace F I J S ≃ₗ[F] SampleSpace F I J S)
    (u : SampleSpace F I J S) :
    let K : SampleSpace F I J S ≃ₗ[F] SampleSpace F I J S :=
      sampleShear row n l (fun j => (l (col j)).1) (χ ∘ col) g
    let w := D.symm u
    (K.trans D).symm u =
      (w.1, fun i => w.2.1 i + (n * w.1) • l i,
        fun j => w.2.2.1 j + χ (col j) * (w.2.1 (row j) + (n * w.1) • l (row j)).1 -
          (l (col j)).1 * (w.2.1 (row j) + (n * w.1) • l (row j)).2 +
          n * w.1 * g j, w.2.2.2) ∧
    D (K ((K.trans D).symm u)) = u ∧
    (K.trans D).symm (D (K u)) = u := by
  intro K w
  exact ⟨rfl, (K.trans D).apply_symm_apply u, (K.trans D).symm_apply_apply u⟩

end Q484.Height
