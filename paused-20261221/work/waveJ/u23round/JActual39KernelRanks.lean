import Q484.Main.RationalRanks
import Q484.TenBridge.Ganz
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

def actual39_kernel_family {n m r : ℕ}
    (E : Matrix (Fin r) (Fin n × Fin m) ℚ) :=
  ganzFamily (Module.finBasis ℚ (LinearMap.ker E.mulVecLin))

theorem actual39_kernel_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m r : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (E : Matrix (Fin r) (Fin n × Fin m) ℚ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (hrows : ∀ y, y ∈ rationalPart (Submodule.span (AlgebraicClosure ℚ)
      (Set.range (F.columns D))) ↔ ∀ i, (∑ z, E i z * y z) = 0) :
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank (actual39_kernel_family E) ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank (actual39_kernel_family E) := by
  apply effective_ranks refs flux seed A b x (actual39_kernel_family E) F D hD hb
  refine (ganzFamily_span (Module.finBasis ℚ (LinearMap.ker E.mulVecLin))).trans ?_
  ext y
  rw [hrows, LinearMap.mem_ker]
  change E.mulVec y = 0 ↔ _
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i
end
end Q484.Main
