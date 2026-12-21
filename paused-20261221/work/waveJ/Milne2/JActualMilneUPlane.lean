import PlaneATG484
import N1EveryBasisATG
namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem actualMilnePlaneWitness (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : sjATG71N7 n6CompleteTargets)
    (flat : atgComplexFlat25)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal) :
    ∃ raw : ProbeGlobalCost, SJPlaneN7 raw ∧ basisLogarithmsAt K p L A E := by
  obtain ⟨raw, hraw⟩ := sjPlaneExistsFromATG484 flat
  exact ⟨raw, hraw, n1EveryBasisATG refs extension comparison boundary
    ⟨raw, hraw⟩ K p L hd A E hu⟩

end Q484.Main
