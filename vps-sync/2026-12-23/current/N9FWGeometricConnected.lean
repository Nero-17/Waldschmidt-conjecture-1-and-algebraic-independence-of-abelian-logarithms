import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

private theorem fwConnectedExtension {K F : Type} [Field K] [Field F] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [ConnectedSpace X]
    (g : Spec (.of F) ⟶ Spec (.of K)) :
    ConnectedSpace ↥(pullback f g : Scheme.{0}) := by
  haveI := LocallyOfFiniteType.jacobsonSpace f
  haveI : Surjective g := ⟨fun x => ⟨(⊥ : PrimeSpectrum F), Subsingleton.elim _ _⟩⟩
  let q := pullback.fst f g
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, hb⟩ := q.surjective a
  refine { toNonempty := ⟨b⟩, toPreconnectedSpace := preconnectedSpace_iff_univ.mpr ?_ }
  intro U V hu hv cover nu nv
  have hc : Set.univ ⊆ (q '' U) ∪ (q '' V) := by
    intro x _
    obtain ⟨y,rfl⟩ := q.surjective x
    rcases cover (Set.mem_univ y) with h | h
    · exact Or.inl ⟨y,h,rfl⟩
    · exact Or.inr ⟨y,h,rfl⟩
  obtain ⟨u,_,hu'⟩ := nu
  obtain ⟨v,_,hv'⟩ := nv
  obtain ⟨w,_,hw⟩ := isPreconnected_univ _ _ (q.isOpenMap U hu) (q.isOpenMap V hv) hc
    ⟨q u,Set.mem_univ _,u,hu',rfl⟩ ⟨q v,Set.mem_univ _,v,hv',rfl⟩
  obtain ⟨x,⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩,hx⟩ := nonempty_inter_closedPoints
    (show ((q '' U) ∩ (q '' V)).Nonempty from ⟨w,hw⟩)
    ((q.isOpenMap U hu).inter (q.isOpenMap V hv)).isLocallyClosed
  let p := (pointEquivClosedPoint f).symm ⟨x,hx⟩
  have hpx : p.val (IsLocalRing.closedPoint K) = x :=
    congrArg Subtype.val ((pointEquivClosedPoint f).apply_symm_apply ⟨x,hx⟩)
  have hr (t : ↥(pullback f g : Scheme.{0})) (ht : q t = x) :
      t ∈ Set.range (pullback.snd p.val q) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨IsLocalRing.closedPoint K,hpx.trans ht.symm⟩
  obtain ⟨i,hi⟩ := hr y ey
  obtain ⟨j,hj⟩ := hr z ez
  haveI : IsIso (p.val ≫ f) := by rw [p.property]; infer_instance
  let e := pullbackRightPullbackFstIso f g p.val
  have hij : i = j := e.hom.homeomorph.injective
    ((pullback.snd (p.val ≫ f) g).homeomorph.injective (Subsingleton.elim _ _))
  have hyz : y = z := hi.symm.trans ((congrArg (pullback.snd p.val q) hij).trans hj)
  exact ⟨y,Set.mem_univ _,hy,hyz.symm ▸ hz⟩

private noncomputable def fwClosureLift (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
private theorem fwGeomConnected {K : Type} [Field K] (A : AbelianVariety K) :
    GeometricallyConnected A.variety.hom := by
  constructor
  intro F _ s Z fst snd sq
  let g := fieldSpecMap F (AlgebraicClosure F)
  letI : Algebra K (AlgebraicClosure F) := (Spec.preimage (g ≫ s)).hom.toAlgebra
  have hg : g ≫ s = fieldSpecMap K (AlgebraicClosure F) := (Spec.map_preimage _).symm
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure F := fwClosureLift K (AlgebraicClosure F)
  let u := Spec.map (CommRingCat.ofHom e.toRingHom)
  let t := fieldSpecMap K (AlgebraicClosure K)
  have he : g ≫ s = u ≫ t := by
    rw [hg]
    change Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure F))) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (e.commutes x).symm
  haveI : ConnectedSpace ↥(pullback A.variety.hom t : Scheme.{0}) := A.connected
  haveI : ConnectedSpace ↥(pullback A.variety.hom (g ≫ s) : Scheme.{0}) := by
    rw [he, ← (pullbackLeftPullbackSndIso A.variety.hom t u).hom.homeomorph.connectedSpace_iff]
    exact fwConnectedExtension (pullback.snd A.variety.hom t) u
  haveI : Surjective g := ⟨fun x => ⟨(⊥ : PrimeSpectrum (AlgebraicClosure F)),Subsingleton.elim _ _⟩⟩
  let d := pullbackLeftPullbackSndIso A.variety.hom s g
  haveI := d.inv.surjective.connectedSpace d.inv.continuous
  haveI := (pullback.fst (pullback.snd A.variety.hom s) g).surjective.connectedSpace
    (pullback.fst (pullback.snd A.variety.hom s) g).continuous
  exact sq.isoPullback.inv.surjective.connectedSpace sq.isoPullback.inv.continuous

theorem fwPowerGeomConnected {K : Type} [Field K] (A : AbelianVariety K) (k : ℕ) :
    GeometricallyConnected (incidencePower (Fin k) A.variety).hom := by
  let S := Spec (.of K)
  let R : ObjectProperty (Over S) := fun Y => GeometricallyConnected Y.hom
  have : R.IsClosedUnderIsomorphisms := by
    constructor
    intro Y Z e hY
    haveI : IsIso e.inv.left := (Over.forget S).map_isIso e.inv
    change GeometricallyConnected Z.hom
    rw [← Over.w e.inv]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected e.inv.left _).mpr hY
  have : R.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, _⟩
    let e : limit F ≅ 𝟙_ (Over S) := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) isTerminalTensorUnit F.uniqueFromEmpty
    apply R.prop_of_iso e.symm
    change GeometricallyConnected (𝟙 S)
    constructor
    intro F _ s Z fst snd sq
    haveI : ConnectedSpace ↥(pullback (𝟙 S) s : Scheme.{0}) := by
      rw [(pullback.snd (𝟙 S) s).homeomorph.connectedSpace_iff]
      infer_instance
    exact sq.isoPullback.inv.surjective.connectedSpace sq.isoPullback.inv.continuous
  have : R.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F,hF⟩
    let Y := F.obj ⟨WalkingPair.left⟩
    let Z := F.obj ⟨WalkingPair.right⟩
    let e : limit F ≅ Y ⊗ Z := IsLimit.conePointsIsoOfNatIso
      (limit.isLimit F) (tensorProductIsBinaryProduct Y Z) (diagramIsoPair F)
    apply R.prop_of_iso e.symm
    haveI : GeometricallyConnected Y.hom := hF ⟨WalkingPair.left⟩
    haveI : GeometricallyConnected Z.hom := hF ⟨WalkingPair.right⟩
    change GeometricallyConnected (pullback.fst Y.hom Z.hom ≫ Y.hom)
    exact GeometricallyConnected.comp _ _
  have : R.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact R.prop_of_isLimit_fan (productIsProduct (fun _ : Fin k => A.variety))
    (fun _ => fwGeomConnected A)

theorem fwGeometricConnected {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ) :
    ConnectedSpace ↥(pullback (pullback.snd (incidencePower (Fin k) A.variety).hom s)
      (fieldSpecMap L (AlgebraicClosure L)) : Scheme.{0}) := by
  haveI := fwPowerGeomConnected A k
  exact GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
end Q484.Local
