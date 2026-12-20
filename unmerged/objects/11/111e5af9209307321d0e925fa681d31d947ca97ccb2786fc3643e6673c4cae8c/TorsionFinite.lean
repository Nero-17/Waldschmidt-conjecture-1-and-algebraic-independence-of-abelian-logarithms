import Q484.Refs25.TorsionBase
import Q484.Geometry.Abelian
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

namespace Q484.Local
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

private theorem fwIncidencePowerProperty {S : Scheme.{0}} (W : MorphismProperty Scheme.{0})
    [W.IsStableUnderComposition] [W.IsStableUnderBaseChange]
    (hiso : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsIso f], W f) {I : Type} [Finite I] {X P : Over S}
    (π : I → (P ⟶ X)) (h : IsLimit (Fan.mk (f := fun _ : I => X) P π))
    (hX : W X.hom) : W P.hom := by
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
  exact R.prop_of_isLimit_fan h (fun _ => hX)

variable {K : Type} [Field K] (A : AbelianVariety K)

private theorem fwProperPower (X : Over (Spec (.of K))) [IsProper X.hom] (κ : Type) [Finite κ] :
    IsProper (incidencePower κ X).hom :=
  fwIncidencePowerProperty @IsProper (by intros; infer_instance)
    (Pi.π (fun _ : κ => X)) (productIsProduct (fun _ : κ => X)) inferInstance

theorem fwFiniteType (k : ℕ) :
    LocallyOfFiniteType (incidencePower (Fin k) A.variety).hom := by
  have := fwProperPower A.variety (Fin k)
  infer_instance

theorem fwOfFiniteType (k : ℕ) :
    QuasiCompact (incidencePower (Fin k) A.variety).hom := by
  have := fwProperPower A.variety (Fin k)
  infer_instance

theorem fwNoetherian {L : Type} [Field L] (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ) :
    TopologicalSpace.NoetherianSpace ↥(fwBase A s k) := by
  have := fwProperPower A.variety (Fin k)
  have hl : IsLocallyNoetherian (fwBase A s k) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (pullback.snd (incidencePower (Fin k) A.variety).hom s)
  have hc : CompactSpace ↥(fwBase A s k) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd (incidencePower (Fin k) A.variety).hom s)
  have hn : AlgebraicGeometry.IsNoetherian (fwBase A s k) := ⟨⟩
  infer_instance

end Q484.Local
