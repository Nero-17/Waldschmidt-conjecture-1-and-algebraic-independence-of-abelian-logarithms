import Q484.HeightFull.LineComplement
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
namespace Q484.Height
open AffineSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
#synth HasRingHomProperty @LocallyOfFiniteType.{0} RingHom.FiniteType
#synth IsZariskiLocalAtTarget @LocallyOfFiniteType.{0}
#synth IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{0}
#check HasRingHomProperty.iff_of_openCover
#check IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
theorem goodLineFanProperty {S : Scheme.{0}} (W : MorphismProperty Scheme.{0})
    [W.IsStableUnderComposition] [W.IsStableUnderBaseChange]
    (hiso : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsIso f], W f) {I : Type} [Finite I] {X : I → Over S} {P : Over S}
    (π : ∀ i, P ⟶ X i) (h : IsLimit (Fan.mk (f := X) P π))
    (hX : ∀ i, W (X i).hom) : W P.hom := by
  let R : ObjectProperty (Over S) := fun Y => W Y.hom
  have : R.IsClosedUnderIsomorphisms := by
    constructor
    intro Y Z e hY
    change W Z.hom
    have : IsIso e.inv.left := (Over.forget S).map_isIso e.inv
    rw [← Over.w e.inv]
    exact W.comp_mem _ _ (hiso e.inv.left) hY
  have : R.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, _⟩
    let e : limit F ≅ 𝟙_ (Over S) := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) isTerminalTensorUnit F.uniqueFromEmpty
    exact R.prop_of_iso e.symm (hiso (𝟙 S))
  have : R.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, hF⟩
    let Y := F.obj ⟨WalkingPair.left⟩
    let Z := F.obj ⟨WalkingPair.right⟩
    let e : limit F ≅ Y ⊗ Z := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) (tensorProductIsBinaryProduct Y Z) (diagramIsoPair F)
    apply R.prop_of_iso e.symm
    change W (pullback.fst Y.hom Z.hom ≫ Y.hom)
    exact W.comp_mem _ _ (W.pullback_fst _ _ (hF ⟨WalkingPair.right⟩)) (hF ⟨WalkingPair.left⟩)
  have : R.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact R.prop_of_isLimit_fan h hX

variable {T : Scheme.{0}} {E : Over T} {zero : T ⟶ E.left}

/-- A trivialization of the full inverse image, carrying the zero vector to the zero section. -/
def GoodLineChart (E : Over T) (zero : T ⟶ E.left) (U : T.Opens) : Prop :=
  ∃ e : 𝔸(Unit; U.toScheme) ≅ (E.hom ⁻¹ᵁ U).toScheme,
    e.hom ≫ (E.hom ∣_ U) = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ∧
    homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ e.hom ≫ (E.hom ⁻¹ᵁ U).ι = U.ι ≫ zero

theorem GoodLineChart.chart {U : T.Opens} (h : GoodLineChart E zero U) :
    LineChart E zero U := by
  obtain ⟨e, he, hz⟩ := h
  refine ⟨e.hom ≫ (E.hom ⁻¹ᵁ U).ι, inferInstance, ?_, hz⟩
  rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he]

theorem goodLineProperties (h : ∀ y : T, ∃ U : T.Opens, y ∈ U ∧ GoodLineChart E zero U) :
    IsSeparated E.hom ∧ LocallyOfFiniteType E.hom := by
  constructor
  · apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsSeparated.{0})
    intro y
    obtain ⟨U, hy, e, he, _⟩ := h y
    refine ⟨U, hy, ?_⟩
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated.{0}) e.hom, he]
    infer_instance
  · apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @LocallyOfFiniteType.{0})
    intro y
    obtain ⟨U, hy, e, he, _⟩ := h y
    refine ⟨U, hy, ?_⟩
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFiniteType.{0}) e.hom, he]
    infer_instance

end Q484.Height


