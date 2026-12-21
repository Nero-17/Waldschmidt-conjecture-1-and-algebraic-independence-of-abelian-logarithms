import Q484.Rank.D11ProductMaps

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2200000

theorem d11MilneData23 (P : AbelianVariety ℚ) (desc : d11ClosedDescent P)
    (prodData : d11ProductData P) : d11MilneData P :=
  d11_of_addition P (d11_closed_addition P desc (d11_product_maps P prodData))

theorem d11ProductRank23 (main : allPlacesAbelianLogarithm) (A : AbelianVariety ℚ)
    (simple : d11ClosedSimple A) (desc : d11ClosedDescent A)
    [Module.Finite ℤ A.points]
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      P.MilneFiniteFlat ∧ d11ClosedDescent P ∧ d11ProductData P) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  apply d11_rank main A (d11_simple A simple desc)
  intro P π hπ h
  obtain ⟨flat, descent, prodData⟩ := powers P π hπ h
  exact ⟨flat, d11MilneData23 P descent prodData⟩

#print axioms d11MilneData23
#print axioms d11ProductRank23
end Q484.Rank
