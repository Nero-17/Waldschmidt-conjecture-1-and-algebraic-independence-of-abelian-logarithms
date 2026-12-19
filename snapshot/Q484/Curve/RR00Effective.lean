import Q484.Curve.StollProductFormula

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module

theorem rr00Effective {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (D : (fieldSource k ⟶ C) →₀ ℤ) (h : 0 < finrank k (stollSections C π irr D)) :
    ∃ u : C.left.functionFieldˣ, ∀ x, 0 ≤ (D + stollPrincipal C hxC π irr u) x := by
  classical
  have hn : stollSections C π irr D ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at h
    exact (lt_irrefl _ h)
  by_contra hno
  apply hn
  refine eq_bot_iff.mpr ?_
  intro a ha
  rw [Submodule.mem_bot]
  by_contra hne
  exact hno ⟨Units.mk0 a hne, (stollSections_mem C hxC π irr D (Units.mk0 a hne)).mp ha⟩

#print axioms rr00Effective
end Q484.Curve
