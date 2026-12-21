import Q484.Main.RationalRanks
import Q484.TenBridge.Ganz
namespace Q484.Rank
open MvPolynomial Module
noncomputable section

/-- Ganz, Hexagon 2612.01545v1, pp. 1–2. The columns are the tangent
coordinates of the simultaneous tuple, with the indeterminates indexed
by the supplied rational generators. -/
def actual39_generic_rank {n m s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) : ℕ :=
  ((structuralPolynomial ℚ (fun i (z : Fin n × Fin m) => M i z.1 z.2)).map
    (algebraMap (MvPolynomial (Fin s) ℚ) (FractionRing (MvPolynomial (Fin s) ℚ)))).rank

theorem actual39_generic_grid {n m s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    effectiveSpaceRank M = actual39_generic_rank M := by
  let f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin s) ℚ)
    (FractionRing (MvPolynomial (Fin s) ℚ))
  have he : (aeval (fun i : Fin s => f (X i)) :
      MvPolynomial (Fin s) ℚ →ₐ[ℚ] FractionRing (MvPolynomial (Fin s) ℚ)) = f := by
    ext i
    simp
  have hz : AlgebraicIndependent ℚ (fun i : Fin s => f (X i)) := by
    change Function.Injective (aeval (fun i : Fin s => f (X i)) :
      MvPolynomial (Fin s) ℚ →ₐ[ℚ] FractionRing (MvPolynomial (Fin s) ℚ))
    rw [he]
    exact IsFractionRing.injective _ _
  rw [effectiveSpaceRank_eq, matrixSpaceRank_span ℚ _ _ hz, he]
  rfl

theorem actual39_ganz_basis {n m s : ℕ} {V : Submodule ℚ (Fin n × Fin m → ℚ)}
    (b : Basis (Fin s) ℚ V) :
    actual39_generic_rank (ganzFamily b) = matrixSpaceRank ℚ V := by
  rw [← actual39_generic_grid, effectiveSpaceRank_eq, ganzFamily_span]

theorem actual39_ganz_zero {n m : ℕ} (M : Fin 0 → Matrix (Fin n) (Fin m) ℚ) :
    actual39_generic_rank M = 0 := by
  rw [← actual39_generic_grid]
  apply Nat.eq_zero_of_le_zero
  unfold effectiveSpaceRank
  apply Finset.sup_le
  intro c _
  rw [effectiveRank_eq]
  simp
end
end Q484.Rank
