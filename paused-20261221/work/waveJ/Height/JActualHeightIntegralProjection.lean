import JActualHeightIntegralBasis

namespace Q484.Height

theorem actualLiftedIntegerBasis {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (N : Submodule ℤ_[p] (I → ℤ_[p])) (a : ℕ)
    (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ N)
    (projection : M ≃ₗ[ℤ_[p]] N) (b : Module.Basis I ℤ_[p] M) :
    ∃ B : Matrix I I ℤ, ∃ c : Module.Basis I ℤ_[p] M,
      ∀ i, ∀ x : M, (projection x : I → ℤ_[p]) = (fun j => (B j i : ℤ_[p])) ↔ x = c i := by
  obtain ⟨B,d,hd⟩ := actualIntegralProjectedBasis N a cover (b.map projection)
  refine ⟨B, d.map projection.symm, ?_⟩
  intro i x
  rw [← hd i]
  change (projection x : I → ℤ_[p]) = (d i : I → ℤ_[p]) ↔ x = projection.symm (d i)
  constructor
  · intro h
    apply projection.injective
    rw [projection.apply_symm_apply]
    exact Subtype.ext h
  · intro h
    rw [h, projection.apply_symm_apply]
end Q484.Height
