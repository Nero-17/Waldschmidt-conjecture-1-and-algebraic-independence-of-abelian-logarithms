import Q484.Crystal.ExceptionNeroGroundImage

namespace Q484.Crystal

variable {L K D H U V γ : Type} [Field L] [Field K] [Algebra L K]
    [AddCommGroup D] [Module L D] [AddCommGroup H] [Module L H]
    [AddCommGroup U] [Module L U] [Module K U]
    [AddCommGroup V] [Module L V] [Module K V]

/-- The source equations supply ground-field equations on the readout.
Only subspaces admitting those equations enter the generation test. -/
theorem exceptionNeroPreimageGround [IsScalarTower L K U] (ι : D →ₗ[L] U) (κ : H →ₗ[L] V)
    (source : exceptionNeroExpansions K ι) (target : exceptionNeroExpansions K κ)
    (extendRows : ∀ r : H →ₗ[L] L, ∃ ρ : V →ₗ[K] K,
      ∀ h, ρ (κ h) = algebraMap L K (r h))
    (T : U →ₗ[K] V) (t : D →ₗ[L] H) (ht : ∀ d, T (ι d) = κ (t d))
    (W : Submodule K U) (hw : exceptionNeroReadoutRows ι W)
    (B : Submodule K V) (lift : B ≤ LinearMap.range T) (pre : B.comap T ≤ W)
    (A : γ → V → V) (act : γ → U → U)
    (equiv : ∀ g x, T (act g x) = A g (T x))
    (stable : ∀ g x, x ∈ W → act g x ∈ W)
    (generate : ∀ S : Submodule K V, exceptionNeroReadoutRows κ S → B ≤ S →
      (∀ g y, y ∈ S → A g y ∈ S) → LinearMap.range T ≤ S) : W = ⊤ := by
  refine exceptionNeroPreimageDefined T B W A lift pre ?_
    (exceptionNeroReadoutRows κ)
    (exceptionNeroGroundImage ι κ source target extendRows T t ht W hw) generate
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨act g x,stable g x hx,equiv g x⟩

#print axioms exceptionNeroPreimageGround
end Q484.Crystal
