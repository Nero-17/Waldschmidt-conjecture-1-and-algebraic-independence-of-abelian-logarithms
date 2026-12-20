import Q484.Rank.D11DescendFiber23
import Q484.Rank.D11SmoothDown23

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry

theorem d11_descend_actual23 (A : AbelianVariety ℚ) : d11ClosedDescent A := by
  apply d11_descend_smooth23 A
  intro X gx cx hr ht hf hp hc
  letI : GrpObj X := gx
  letI : IsCommMonObj X := cx
  letI : AlgebraicGeometry.IsReduced X.left := hr
  letI : LocallyOfFiniteType X.hom := ht
  exact d11SmoothDown23 X

theorem d11_actual_closed_rank23 (main : allPlacesAbelianLogarithm) (A : AbelianVariety ℚ)
    (simple : d11ClosedSimple A)
    (hfinite : @Module.Finite ℤ A.points Int.instSemiring
      (schemePointsGroup A.variety (fieldSource ℚ)).toAddCommMonoid
      (@AddCommGroup.toIntModule A.points (schemePointsGroup A.variety (fieldSource ℚ))))
    (milne : ∀ P : AbelianVariety ℚ, d11ComplementMaps P)
    (flat : ∀ P : AbelianVariety ℚ, P.MilneFiniteFlat) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A :=
  by
    letI : AddCommGroup A.points := schemePointsGroup A.variety (fieldSource ℚ)
    letI : Module ℤ A.points := AddCommGroup.toIntModule A.points
    letI : Module.Finite ℤ A.points := hfinite
    exact d11_closed_rank main A simple d11_descend_actual23 milne flat

#print axioms d11_descend_actual23
#print axioms d11_actual_closed_rank23
end Q484.Rank
