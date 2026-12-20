import Q484.Geometry.Milne
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.Topology.LocallyConstant.Basic

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Rank

/-- The degree of a finite flat map to an abelian variety can be read at any point. -/
theorem d11FlatRank25 (W P : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
    (hf : IsFinite a.left) (ht : Flat a.left) (x y : P.variety.left) :
    a.left.finrank x = a.left.finrank y := by
  have := P.connected_base
  have := LocallyOfFiniteType.isLocallyNoetherian P.variety.hom
  have : LocallyOfFinitePresentation a.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact a.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace x y

end Q484.Rank
