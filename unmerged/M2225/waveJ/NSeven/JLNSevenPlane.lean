import PlaneATG484
import Q484.Main.Introduction25
import Q484.Main.JointLogarithmsRank25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem jlPlaneIntroductionLogarithms (refs : ClassicalReferences)
    (source : n7PositiveExtension) (boundary : sjATG71N7 n6CompleteTargets)
    (flat : atgComplexFlat25) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
        basisLogarithmsAt K p L A E) := by
  obtain ⟨flux, cost, ordinary⟩ := firstSpectrumActualInjective23 source boundary
    (sjPlaneExistsFromATG484 flat)
  obtain ⟨universal, abelian⟩ := logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)
  refine ⟨universal, abelian, ?_⟩
  intro K _ _ _ _ p _ L _ _ _ _ _ _ hd A E hu
  exact all_places_basis_logarithms universal abelian K p L hd A E hu (refs.dimension A)

end Q484.Main
#print axioms Q484.Main.jlPlaneIntroductionLogarithms
