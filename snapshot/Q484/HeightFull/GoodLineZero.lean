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
  have : IsClosedImmersion (zero ≫ E.hom) := by rw [goodLine_zero_section h]; infer_instance
  exact IsClosedImmersion.of_comp zero E.hom

noncomputable def goodLineOpen
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) : E.left.Opens :=
  ⟨(Set.range zero)ᶜ, by
    have := goodLine_zero_closed h
    exact zero.isClosedEmbedding.isClosed_range.isOpen_compl⟩

noncomputable abbrev goodLinePunctured
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) : Over T :=
  Over.mk ((goodLineOpen h).ι ≫ E.hom)

noncomputable def goodLineInclusion
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) : goodLinePunctured h ⟶ E :=
  Over.homMk (goodLineOpen h).ι rfl

instance goodLineInclusion_open
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) :
    IsOpenImmersion (goodLineInclusion h).left :=
  inferInstanceAs (IsOpenImmersion (goodLineOpen h).ι)

theorem goodLineInclusion_range
    (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) :
    Set.range (goodLineInclusion h).left = (Set.range zero)ᶜ := by
  change ((goodLineOpen h).ι.opensRange : Set E.left) = _
  rw [Scheme.Opens.opensRange_ι]
  rfl

end Q484.Height
