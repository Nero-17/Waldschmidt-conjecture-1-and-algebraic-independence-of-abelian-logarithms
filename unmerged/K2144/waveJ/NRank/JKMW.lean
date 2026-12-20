import Q484.Main.JointLogarithmsRank25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem jointLogarithmsRankOfMordellWeilK
    (refs : ClassicalReferences)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points)
    (sections : ∀ P : AbelianVariety ℚ, d11MilneIsogeny24 P)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  letI : Module.Finite ℤ A.points := mw A
  exact jointLogarithmsRank25 refs source boundary plane A simple
    (fun P _ _ _ => sections P)

end Q484.Main
