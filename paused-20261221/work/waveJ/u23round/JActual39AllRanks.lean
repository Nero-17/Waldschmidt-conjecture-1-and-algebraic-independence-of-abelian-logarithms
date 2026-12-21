import JActual39Geometry
import JActual39DescentRanks
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 2400000 in
theorem actual39_all_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    ∃ (s : ℕ) (M : Fin s → Matrix (Fin n) (Fin m) ℚ),
      ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
        structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank M ∧
        (basisLogMatrix A b p x).rank = effectiveSpaceRank M := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F,D,hD,hb,s,P,C,T,hf,hp⟩ :=
    actual39_geometric_coordinates (abelian_from_references refs flux seed) A b x 2
  exact ⟨s,fun j => Matrix.of fun i l => P (i,l) j,
    actual39_descent_ranks refs flux seed A b x F D hD hb P C T hf hp⟩
end Q484.Main
