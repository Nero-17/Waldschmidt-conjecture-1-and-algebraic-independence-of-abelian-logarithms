import Q484.Geometry.ProperFunctions
import Q484.Geometry.OrbitDense
import Q484.Geometry.BasePoints
import Q484.Rank.BaseReduced
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]

private theorem productConnected (A : AbelianVariety K)
    [LocallyOfFiniteType (A.variety ⨯ A.variety).hom] :
    ConnectedSpace ↥(A.variety ⨯ A.variety).left := by
  let L := AlgebraicClosure K
  let X := A.variety
  let P := X ⨯ X
  let S := Over.mk (fieldSpecMap K L)
  let B := Over.mk (pullback.fst X.hom (fieldSpecMap K L) ≫ X.hom)
  let fst : B ⟶ X := Over.homMk (pullback.fst _ _) rfl
  let snd : B ⟶ S := Over.homMk (pullback.snd X.hom (fieldSpecMap K L)) pullback.condition.symm
  let lift (x : S ⟶ X) : S ⟶ B := Over.homMk (ambientBasePoint x).left (by
    change _ ≫ pullback.fst X.hom (fieldSpecMap K L) ≫ X.hom = _
    rw [← Category.assoc,ambientBasePoint_fst,Over.w])
  have lf (x : S ⟶ X) : lift x ≫ fst = x := Over.OverMorphism.ext (ambientBasePoint_fst x)
  have ls (x : S ⟶ X) : lift x ≫ snd = 𝟙 S := Over.OverMorphism.ext (ambientBasePoint_snd x)
  have : ConnectedSpace ↥B.left := A.connected
  let val (x : S ⟶ P) : P.left := x.left (⊥ : PrimeSpectrum L)
  let o : S ⟶ X := 1
  let c := connectedComponent (val (prod.lift o o))
  have step (f : B ⟶ P) (x y : S ⟶ X) (hx : val (lift x ≫ f) ∈ c) :
      val (lift y ≫ f) ∈ c := by
    have h := isPreconnected_range f.left.continuous
    have hi : val (lift x ≫ f) ∈ Set.range f.left :=
      ⟨(lift x).left (⊥ : PrimeSpectrum L),rfl⟩
    have hj : val (lift y ≫ f) ∈ Set.range f.left :=
      ⟨(lift y).left (⊥ : PrimeSpectrum L),rfl⟩
    rw [show c = connectedComponent (val (lift x ≫ f)) from connectedComponent_eq hx]
    exact h.subset_connectedComponent hi hj
  have all (x y : S ⟶ X) : val (prod.lift x y) ∈ c := by
    have h := step (prod.lift fst (snd ≫ o)) o x (by
      rw [← prod.lift_comp,lf,← Category.assoc,ls,Category.id_comp]
      exact mem_connectedComponent)
    rw [← prod.lift_comp,lf,← Category.assoc,ls,Category.id_comp] at h
    have g := step (prod.lift (snd ≫ x) fst) o y (by
      rw [← prod.lift_comp,lf,← Category.assoc,ls,Category.id_comp]
      exact h)
    rwa [← prod.lift_comp,lf,← Category.assoc,ls,Category.id_comp] at g
  have hs : Surjective (fieldSpecMap K L) := by
    refine (show Flat (fieldSpecMap K L) ∧ Surjective (fieldSpecMap K L) from ?_).2
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    change (algebraMap K L).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have : LocallyOfFiniteType (ambientBase P L).hom := by
    change LocallyOfFiniteType (pullback.snd P.hom (fieldSpecMap K L))
    infer_instance
  let p := pullback.fst P.hom (fieldSpecMap K L)
  have eq : c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨u,rfl⟩ := p.surjective z
    have inc : Set.range (pointSupport (ambientBase P L)) ⊆ p ⁻¹' c := by
      rintro _ ⟨y,rfl⟩
      let t := ambientForgetPoint y
      change val t ∈ c
      simpa only [prod.lift_fst_snd] using all (t ≫ prod.fst) (t ≫ prod.snd)
    exact closure_minimal inc (isClosed_connectedComponent.preimage p.continuous)
      (denseRange_pointSupport (ambientBase P L) u)
  exact connectedSpace_iff_univ.mpr (eq ▸ (show IsConnected c from isConnected_connectedComponent))

theorem vectorProductConstant (A : AbelianVariety K)
    (x : Γ((A.variety ⨯ A.variety).left, ⊤)) :
    ∃ k : K, x = baseConstant (A.variety ⨯ A.variety) k := by
  let P := A.variety ⨯ A.variety
  let o : fieldSource K ⟶ P := prod.lift A.origin A.origin
  have e : P.hom = (Over.prodLeftIsoPullback A.variety A.variety).hom ≫
      pullback.fst A.variety.hom A.variety.hom ≫ A.variety.hom := by
    rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
  have : Smooth P.hom := by rw [e]; infer_instance
  have : IsProper P.hom := by rw [e]; infer_instance
  have := productConnected A
  have := Q484.Rank.reduced_smooth_scheme P.hom
  let f := P.hom
  let X := P.left
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    have : UniversallyClosed f := inferInstanceAs (UniversallyClosed P.hom)
    infer_instance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have : CompactSpace X := (quasiCompact_iff_compactSpace P.hom).mp inferInstance
  have : ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    X.toSpecΓ.surjective.connectedSpace X.toSpecΓ.continuous
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ P.hom.appTop
  have hi : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed P.hom
  have : Ring.KrullDimLE 0 Γ(X, ⊤) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' F.hom hi I
      ((hI.comap F.hom).isMaximal')
  let ev := (o.left.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  have : Nontrivial Γ(X, ⊤) := ev.domain_nontrivial
  have hfield := connectedField Γ(X, ⊤)
  have hinj : Function.Injective ev := by
    letI := hfield.toField
    exact ev.injective
  refine ⟨ev x, hinj ?_⟩
  have hw : o.left ≫ P.hom = 𝟙 (Spec (.of K)) := Over.w o
  change ev x = (Scheme.ΓSpecIso (.of K)).hom ((o.left ≫ P.hom).appTop
    ((Scheme.ΓSpecIso (.of K)).inv (ev x)))
  rw [hw]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id (ev x)).symm


#print axioms vectorProductConstant
end Q484.HeightFull
