import Q484.Main.EveryBasis
import Q484.Spectral.ATGTriangle25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem n1EveryBasisATG (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal) :
    basisLogarithmsAt K p L A E := by
  obtain ⟨flux, seed⟩ := firstSpectrumActualInjective23
    (extensionFromATG25 extension comparison) boundary plane
  obtain ⟨cost, ordinary⟩ := seed
  exact logarithms_in_every_basis refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl) K p L hd A E hu

end Q484.Main
#print axioms Q484.Main.n1EveryBasisATG
