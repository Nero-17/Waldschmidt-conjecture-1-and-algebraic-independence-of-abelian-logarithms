import PlaneATG484
import Q484.Main.EveryBasis
import Q484.Main.JointLogarithmsRank25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem jkPlaneLogarithmsEveryBasis (refs : ClassicalReferences)
    (source : n7PositiveExtension) (boundary : sjATG71N7 n6CompleteTargets)
    (flat : atgComplexFlat25)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal) :
    (allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm) ∧
      basisLogarithmsAt K p L A E := by
  obtain ⟨raw, plane⟩ := sjPlaneExistsFromATG484 flat
  obtain ⟨flux, cost, ordinary⟩ :=
    firstSpectrumActualInjective23 source boundary ⟨raw, plane⟩
  constructor
  · exact logarithms_all_places refs.inputs ordinaryTargets
      (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
      ordinary id (fun _ _ => rfl)
  · exact logarithms_in_every_basis refs.inputs ordinaryTargets
      (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
      ordinary id (fun _ _ => rfl) K p L hd A E hu

end Q484.Main
#print axioms Q484.Main.jkPlaneLogarithmsEveryBasis
