import Q484.HeightFull.GoodLineModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
open AffineSpace
set_option backward.isDefEq.respectTransparency false
variable {T : Scheme.{0}} {E : Over T} {zero : T ⟶ E.left}

theorem lineChart_zero_section
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ LineChart E zero U) :
    zero ≫ E.hom = 𝟙 T := by
  refine Scheme.hom_ext_of_forall _ _ fun y => ?_
  obtain ⟨U, hy, e, _, he, hz⟩ := h y
  refine ⟨U, hy, ?_⟩
  rw [← Category.assoc, ← hz, Category.assoc, he, ← Category.assoc,
    homOfVector_over, Category.id_comp, Category.comp_id]

theorem goodLine_zero_section
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) :
    zero ≫ E.hom = 𝟙 T := by
  apply lineChart_zero_section
  intro y
  obtain ⟨U, hy, hu⟩ := h y
  exact ⟨U, hy, hu.chart⟩

theorem goodLine_zero_closed
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) :
    IsClosedImmersion zero := by
  have hs := (goodLineProperties h).1
  exact isClosedImmersion_of_comp_eq_id _ _ (goodLine_zero_section h)

end Q484.Height
