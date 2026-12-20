import Q484.HeightFull.ActualArrowDescendBase
import Q484.Spread.Connected
import Q484.Geometry.ProperFunctions

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem constantWithSection {L : Type} [Field L] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of L)) [IsProper f] [ConnectedSpace X] [AlgebraicGeometry.IsReduced X]
    (o : Spec (.of L) ⟶ X) (hw : o ≫ f = 𝟙 (Spec (.of L))) (x : Γ(X, ⊤)) :
    ∃ k : L, x = f.appTop ((Scheme.ΓSpecIso (.of L)).inv k) := by
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    have : UniversallyClosed f := inferInstanceAs (UniversallyClosed f)
    infer_instance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    X.toSpecΓ.surjective.connectedSpace X.toSpecΓ.continuous
  let F := (Scheme.ΓSpecIso (.of L)).inv ≫ f.appTop
  have hi : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  have : Ring.KrullDimLE 0 Γ(X, ⊤) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' F.hom hi I
      ((hI.comap F.hom).isMaximal')
  let ev := (o.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom
  have : Nontrivial Γ(X, ⊤) := ev.domain_nontrivial
  have hfield := connectedField Γ(X, ⊤)
  have hinj : Function.Injective ev := by
    letI := hfield.toField
    exact ev.injective
  refine ⟨ev x, hinj ?_⟩

  change ev x = (Scheme.ΓSpecIso (.of L)).hom ((o ≫ f).appTop
    ((Scheme.ΓSpecIso (.of L)).inv (ev x)))
  rw [hw]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).inv_hom_id (ev x)).symm

theorem actualBostArrowConstant {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety K) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (x : Γ((actualArrowTest L A.variety).left, ⊤)) :
    ∃ k : L, x = (actualArrowSecond L A.variety).left.appTop
      ((Scheme.ΓSpecIso (.of L)).inv k) := by
  let f := pullback.snd A.variety.hom (fieldSpecMap K L)
  letI := Q484.Spread.baseChangeConnected L A
  have hs : Surjective (fieldSpecMap L (AlgebraicClosure L)) := by
    refine (show Flat (fieldSpecMap L (AlgebraicClosure L)) ∧
      Surjective (fieldSpecMap L (AlgebraicClosure L)) from ?_).2
    apply (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))).mpr
    change (algebraMap L (AlgebraicClosure L)).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  letI : ConnectedSpace ↥(pullback A.variety.hom (fieldSpecMap K L) : Scheme.{0}) :=
    (pullback.fst f (fieldSpecMap L (AlgebraicClosure L))).surjective.connectedSpace
      (Scheme.Hom.continuous _)
  letI := reduced_smooth_scheme (pullback.snd A.variety.hom (fieldSpecMap K L))
  have hw : A.origin.left ≫ A.variety.hom = 𝟙 (Spec (.of K)) := Over.w A.origin
  exact constantWithSection (pullback.snd A.variety.hom (fieldSpecMap K L))
    (pullback.lift (fieldSpecMap K L ≫ A.origin.left) (𝟙 (Spec (.of L)))
      (by rw [Category.assoc, hw, Category.comp_id, Category.id_comp]))
    (pullback.lift_snd _ _ _) x

#print axioms actualBostArrowConstant
end
end Q484.HeightFull
