import Q484.Rank.D11DegreeCorollary24
import Q484.Rank.D11DescendActual23

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2600000

/-- Rational descent is used separately on the original variety and on
each specified limiting power. Only the powers need complementary factors. -/
theorem d11ActualCorollary24 (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    [Module.Finite ℤ A.points]
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      d11MilneIsogeny24 P) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  apply d11DegreeCorollary24 refs flux seed A simple (d11_descend_actual23 A)
  intro P π hπ h
  exact ⟨d11_descend_actual23 P, milne P π hπ h⟩

#print axioms d11ActualCorollary24
end Q484.Main
