import Q484.SignedDirection.Projective

namespace Q484.Signed
open Module
open scoped Matrix Classical
variable {L E κ ν : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E)
    (hi : AlgebraicIndependent ℚ (directionEntries Q T hs b))
    {U V : Submodule ℚ E} (c : Basis κ ℚ U) (c' : Basis ν ℚ V)

include hi in
theorem direction_injective (hu : U ≠ ⊥) (hv : V ≠ ⊥) :
    basisPR Q T c ≠ 0 ∧ basisPR Q T c' ≠ 0 ∧
    ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q T c i = t * basisPR Q T c' i) ↔ U = V) ∧
    (∀ d : Basis ν ℚ U, ∃ a : ℚ, a ≠ 0 ∧ ∀ i,
      basisPR Q T c i = algebraMap ℚ L (a ^ 2) * basisPR Q T d i) :=
  ⟨basisPR_ne_zero Q T hs b hi c hu, basisPR_ne_zero Q T hs b hi c' hv,
    basisPR_projective_iff Q T hs b hi c c', fun d => basisPR_same Q T c d⟩

theorem direction_change_coordinates {W : Type*} [AddCommGroup W] [Module L W]
    (d : Basis ν ℚ U) (e : W ≃ₗ[L] (Fin 2 → L)) (x y : W) (r s : L)
    (hr : r ≠ 0) (hs' : s ≠ 0)
    (hx : signedCoordinates e x = r • basisPR Q T c)
    (hy : signedCoordinates e y = s • basisPR Q T d) :
    ∃ a : ℚ, a ≠ 0 ∧ (r / s * algebraMap ℚ L (a ^ 2)) ≠ 0 ∧
      x = (r / s * algebraMap ℚ L (a ^ 2)) • y := by
  obtain ⟨a,ha,h⟩ := basisPR_same Q T c d
  have he : basisPR Q T c = algebraMap ℚ L (a ^ 2) • basisPR Q T d := funext h
  refine ⟨a,ha,mul_ne_zero (div_ne_zero hr hs')
    ((map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr (pow_ne_zero _ ha)),
    (signedCoordinates_smul e x y _).mpr ?_⟩
  rw [hx,hy,he,smul_smul,smul_smul,mul_right_comm (r / s),div_mul_cancel₀ _ hs']

#print axioms direction_injective
#print axioms direction_change_coordinates
end Q484.Signed
