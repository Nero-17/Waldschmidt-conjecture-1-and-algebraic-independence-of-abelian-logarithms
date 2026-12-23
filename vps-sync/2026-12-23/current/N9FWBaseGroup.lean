import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

namespace Q484.Local
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

private theorem fwBasePowerProperty {S : Scheme.{0}} (W : MorphismProperty Scheme.{0})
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


open scoped CategoryTheory.MonObj Classical
noncomputable section
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem fwBaseSmoothProper :
    Smooth (pullback.snd (incidencePower (Fin k) A.variety).hom s) ∧
    IsProper (pullback.snd (incidencePower (Fin k) A.variety).hom s) := by
  haveI : Smooth (incidencePower (Fin k) A.variety).hom :=
    fwBasePowerProperty @Smooth (by intros; infer_instance)
      (Pi.π (fun _ : Fin k => A.variety)) (productIsProduct (fun _ : Fin k => A.variety))
      inferInstance
  haveI : IsProper (incidencePower (Fin k) A.variety).hom :=
    fwBasePowerProperty @IsProper (by intros; infer_instance)
      (Pi.π (fun _ : Fin k => A.variety)) (productIsProduct (fun _ : Fin k => A.variety))
      inferInstance
  exact ⟨inferInstance,inferInstance⟩

abbrev fwBasePoint :=
  fieldSource L ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)

def fwBaseCoordinates : fwBasePoint A s k ≃ (Fin k → (Over.mk s ⟶ A.variety)) :=
  (fwPointEquiv A s k).symm.trans (fwProductEquiv A s k)

theorem fwBasePointOperations :
    let e := fwBaseCoordinates A s k
    letI : CommGroup (fwBasePoint A s k) := e.commGroup
    e 1 = 1 ∧ (∀ x y, e (x * y) = e x * e y) ∧ (∀ x, e x⁻¹ = (e x)⁻¹) ∧
    ∀ (N : ℕ) (x : Over.mk s ⟶ incidencePower (Fin k) A.variety),
      fwPointEquiv A s k (fwProductPow A s k N x) = (fwPointEquiv A s k x)^N := by
  let e := fwBaseCoordinates A s k
  letI : CommGroup (fwBasePoint A s k) := e.commGroup
  refine ⟨map_one e.mulEquiv, fun x y => map_mul e.mulEquiv x y,
    fun x => map_inv e.mulEquiv x, ?_⟩
  intro N x
  apply e.mulEquiv.injective
  rw [map_pow]
  change e (fwPointEquiv A s k (fwProductPow A s k N x)) =
    e (fwPointEquiv A s k x) ^ N
  simp only [e,fwBaseCoordinates,Equiv.trans_apply,Equiv.symm_apply_apply,
    fwProductPow,Equiv.apply_symm_apply] <;> rfl

theorem fwBasePointPowIff (N : ℕ) (u b : Fin k → (Over.mk s ⟶ A.variety)) :
    letI : CommGroup (fwBasePoint A s k) := (fwBaseCoordinates A s k).commGroup
    (fwPointEquiv A s k (Pi.lift u)) ^ N = (fwPointEquiv A s k (Pi.lift b)) ^ N ↔
      ∀ i, u i ^ N = b i ^ N := by
  letI : CommGroup (fwBasePoint A s k) := (fwBaseCoordinates A s k).commGroup
  have hp := (fwBasePointOperations A s k).2.2.2
  change (fwPointEquiv A s k (Pi.lift u)) ^ N = (fwPointEquiv A s k (Pi.lift b)) ^ N ↔ _
  rw [← hp N, ← hp N, (fwPointEquiv A s k).injective.eq_iff]
  exact fwProductPow_iff A s k N u b
end
end Q484.Local
