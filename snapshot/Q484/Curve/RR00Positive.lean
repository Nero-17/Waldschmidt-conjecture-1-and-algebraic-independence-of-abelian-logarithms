import Q484.Curve.RR00Effective
import Q484.Curve.RR00Principal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module

theorem rr00Positive {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (R : (fieldSource k ⟶ C) →₀ ℤ) (g : ℕ)
    (weak : ∀ d, stollDegree d + 1 - (g : ℤ) ≤ (finrank k (stollSections C π irr d) : ℤ))
    (eff : ∀ d : (fieldSource k ⟶ C) →₀ ℤ, (∀ x, 0 ≤ d x) →
      (finrank k (stollSections C π irr d) : ℤ) - finrank k (stollSections C π irr (R-d)) =
        stollDegree d + 1 - (g : ℤ))
    (D : (fieldSource k ⟶ C) →₀ ℤ) (h : 0 < finrank k (stollSections C π irr D)) :
    (finrank k (stollSections C π irr D) : ℤ) - finrank k (stollSections C π irr (R-D)) =
      stollDegree D + 1 - (g : ℤ) := by
  obtain ⟨r, hr⟩ := rr00Effective C hxC π irr D h
  have deg := stollPrincipal_productFormula C hxC π irr ⟨(g : ℤ), weak⟩ r
  have dual := stollSections_add_principal_finrank C hxC π irr
    (R - D - stollPrincipal C hxC π irr r) r
  rw [sub_add_cancel] at dual
  have eq := eff (D + stollPrincipal C hxC π irr r) hr
  have shift : R - (D + stollPrincipal C hxC π irr r) =
      R - D - stollPrincipal C hxC π irr r := by abel
  rw [stollSections_add_principal_finrank C hxC π irr D r, shift, ← dual,
    map_add stollDegree, deg, add_zero] at eq
  exact eq

#print axioms rr00Positive
end Q484.Curve
