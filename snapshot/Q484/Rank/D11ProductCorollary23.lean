import Q484.Rank.D11MilneData23

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2200000

/-- Use the descent and the product data on the very power presented
by the limiting fan. The reference package supplies finite flatness. -/
theorem d11ProductCorollary23 (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A) (desc : d11ClosedDescent A)
    [Module.Finite ℤ A.points]
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      d11ClosedDescent P ∧ d11ProductData P) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  apply d11_corollary refs flux seed A (d11_simple A simple desc)
  intro P π hπ h
  obtain ⟨descent, data⟩ := powers P π hπ h
  exact d11_closed_addition P descent (d11_product_maps P data)

#print axioms d11ProductCorollary23
end Q484.Main
