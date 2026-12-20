import Q484.Rank.EffectiveAllPlaces

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
variable {n m : ℕ}

/-- Convert a computed rational basis into the family used by the finite grid. -/
def ganzFamily {V : Submodule ℚ (Fin n × Fin m → ℚ)} {s : ℕ}
    (b : Basis (Fin s) ℚ V) (t : Fin s) : Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i j => (b t).val (i,j)

theorem ganzFamily_span {V : Submodule ℚ (Fin n × Fin m → ℚ)} {s : ℕ}
    (b : Basis (Fin s) ℚ V) :
    Submodule.span ℚ (Set.range fun t (z : Fin n × Fin m) =>
      ganzFamily b t z.1 z.2) = V := by
  change Submodule.span ℚ (Set.range (V.subtype ∘ b)) = V
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]

/-- Specialize to the rational matrix space of the tuple, without a spanning
hypothesis. Ganz 1.1(1) supplies an effective basis in the equations model. -/
theorem ganz_basis_all_places (main : allPlacesAbelianLogarithm)
    {m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    {s : ℕ} (basis : Basis (Fin s) ℚ
      (rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))))) :
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank (ganzFamily basis) ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank (ganzFamily basis) :=
  effective_all_places main A b x _ F D hD hb (ganzFamily_span basis)

end
end Q484.Rank
