import Q484.SignedFull.DirectionFull
namespace Q484.Signed
open PowerSeries Module
open scoped Matrix

theorem directionTwoScalars {L E κ ν : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Q : E →ₗ[ℚ] L) (B : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, B x y = B y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q B hs b))
    {U U' : Submodule ℚ E} (c : Basis κ ℚ U) (c' : Basis ν ℚ U') :
    ∀ (x : Bool → L) (r s : L), r ≠ 0 → s ≠ 0 →
    (∀ i, basisPR Q B c i = r * x i) → (∀ i, basisPR Q B c' i = s * x i) →
    U = U' := by
  intro x r s hr hs' hc hc'
  apply (basisPR_projective_iff Q B hs b hi c c').mp
  refine ⟨r / s, div_ne_zero hr hs', ?_⟩
  intro i
  rw [hc i, hc' i, ← mul_assoc, div_mul_cancel₀ _ hs']
end Q484.Signed
