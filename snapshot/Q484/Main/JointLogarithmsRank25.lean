import Q484.Rank.D11ActualCorollary24
import Q484.Spectral.SJActualInjective23

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

/-- The same spectral data give the two logarithm conclusions and the
subgroup rank formula at every prime. Descent on the original variety
and on its specified power is supplied by d11ActualCorollary24. -/
theorem jointLogarithmsRank25 (refs : ClassicalReferences)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    [Module.Finite ℤ A.points]
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      d11MilneIsogeny24 P) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  obtain ⟨flux, seed⟩ := firstSpectrumActualInjective23 source boundary plane
  have rank := d11ActualCorollary24 refs flux seed A simple milne
  obtain ⟨cost, ordinary⟩ := seed
  obtain ⟨universal, abelian⟩ := logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)
  exact ⟨universal, abelian, rank⟩

#print axioms jointLogarithmsRank25
end Q484.Main
