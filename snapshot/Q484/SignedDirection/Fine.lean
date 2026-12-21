import Q484.Height.Integrated
import Q484.Signed.DirectionPR

namespace Q484.Signed
open Module Q484.Height Q484.Crystal

variable {E L F : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [Field L] [CharZero L] [Field F] [CharZero F] [Algebra F L]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F L]
  (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
  (b : Basis (Fin (finrank ℚ E)) ℚ E)

/-- The normalized marked grids of §6.4 suffice at the given finite place. -/
theorem directionEntries_of_fine_grids
    [Fintype (Col (Fin (finrank ℚ E)) (Sym2 (Fin (finrank ℚ E))))]
    [DecidableEq (Col (Fin (finrank ℚ E)) (Sym2 (Fin (finrank ℚ E))))]
    (t : Fin (finrank ℚ E) → L) (g : Sym2 (Fin (finrank ℚ E)) → L)
    (i j : Sym2 (Fin (finrank ℚ E)) → Fin (finrank ℚ E))
    (a β : F) (ha : a ≠ 0)
    (formula : ∀ z, algebraMap F L (a^2) * directionEntries Q T hs b (.inr z) =
      g z - t (i z) * (algebraMap F L a * Q (b (j z))) -
      algebraMap F L β * (algebraMap F L a * Q (b (i z))) *
        (algebraMap F L a * Q (b (j z))))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (levels : HasMarkedGrids U (markedValues (fun k => algebraMap F L a * Q (b k)) t g)) :
    AlgebraicIndependent ℚ (directionEntries Q T hs b) := by
  have hi := joint_of_grids (fun k => Q (b k)) t g
    (fun z => directionEntries Q T hs b (.inr z)) i j a β ha formula U levels
  exact hi.restrictScalars (algebraMap ℚ F).injective

/-- The first direction assertion of §8.2 needs neither signed series nor
any restriction on reduction or endomorphisms. -/
theorem fine_subspace_direction
    (hi : AlgebraicIndependent ℚ (directionEntries Q T hs b))
    {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {U V : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ν ℚ V)
    (hu : U ≠ ⊥) (hv : V ≠ ⊥) :
    basisPR Q T c ≠ 0 ∧ basisPR Q T d ≠ 0 ∧
    ((∃ a : L, a ≠ 0 ∧ ∀ u, basisPR Q T c u = a * basisPR Q T d u) ↔ U = V) ∧
    (∀ d' : Basis ν ℚ U, ∃ a : ℚ, a ≠ 0 ∧ ∀ u,
      basisPR Q T c u = algebraMap ℚ L (a ^ 2) * basisPR Q T d' u) :=
  ⟨basisPR_ne_zero Q T hs b hi c hu, basisPR_ne_zero Q T hs b hi d hv,
    basisPR_projective_iff Q T hs b hi c d, fun d' => basisPR_same Q T c d'⟩

#print axioms directionEntries_of_fine_grids
#print axioms fine_subspace_direction
end Q484.Signed
