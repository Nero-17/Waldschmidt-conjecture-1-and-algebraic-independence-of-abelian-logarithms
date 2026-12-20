import Q484.HeightFull.RankStopProductBase
namespace Q484.HeightFull
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProductBase
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]

private theorem descendConjugateEmbeddings {R : Type} [Field R]
    (a : K →+* R) (u v : R →+* L)
    (hu : ∀ x, u (a x) = algebraMap K L x)
    (hv : ∀ x, v (a x) = algebraMap K L x) :
    ∃ σ : L ≃ₐ[K] L, ∀ x, σ (u x) = v x := by
  letI : Algebra K R := a.toAlgebra
  letI : Algebra R L := u.toAlgebra
  letI : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun x => (hu x).symm
  let b : R →ₐ[K] L := { v with commutes' := hv }
  let σ := AlgEquiv.ofBijective (b.liftNormal L) (AlgHom.normal_bijective K L L _)
  exact ⟨σ,fun x => b.liftNormal_commutes L x⟩

private theorem descendConjugateMaps {X : Scheme} (π : X ⟶ Spec (.of K))
    (f g : Spec (.of L) ⟶ X) (hf : f ≫ π = fieldSpecMap K L)
    (hg : g ≫ π = fieldSpecMap K L)
    (he : f (⊥ : PrimeSpectrum L) = g (⊥ : PrimeSpectrum L)) :
    ∃ σ : L ≃ₐ[K] L, (galoisArrow σ).left ≫ f = g := by
  obtain ⟨⟨x,u⟩,rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective f
  obtain ⟨⟨y,v⟩,rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective g
  change X.fromSpecResidueField x (Spec.map u (⊥ : PrimeSpectrum L)) =
    X.fromSpecResidueField y (Spec.map v (⊥ : PrimeSpectrum L)) at he
  have hxy : x = y := (Scheme.fromSpecResidueField_apply x _).symm.trans
    (he.trans (Scheme.fromSpecResidueField_apply y _))
  subst y
  let a := Spec.preimage (X.fromSpecResidueField x ≫ π)
  have hu : a ≫ u = CommRingCat.ofHom (algebraMap K L) := by
    rw [← Spec.map_inj,Spec.map_comp]
    unfold a
    rw [Spec.map_preimage,← Category.assoc]
    exact hf
  have hv : a ≫ v = CommRingCat.ofHom (algebraMap K L) := by
    rw [← Spec.map_inj,Spec.map_comp]
    unfold a
    rw [Spec.map_preimage,← Category.assoc]
    exact hg
  obtain ⟨σ,hσ⟩ := descendConjugateEmbeddings a.hom u.hom v.hom
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hu))
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv))
  have eq : u ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom = v := by
    apply CommRingCat.hom_ext
    exact RingHom.ext hσ
  refine ⟨σ,?_⟩
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
    Spec.map u ≫ X.fromSpecResidueField x = Spec.map v ≫ X.fromSpecResidueField x
  rw [← Category.assoc,← Spec.map_comp,eq]


end
variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K]
theorem descendOrbit (B : AbelianVariety L) (x y : B.pointsOver K)
    (h : pullback.fst B.variety.hom (fieldSpecMap L K) (baseSupport B K x) =
      pullback.fst B.variety.hom (fieldSpecMap L K) (baseSupport B K y)) :
    ∃ σ : K ≃ₐ[L] K, σ • x = y := by
  letI : IsAlgClosure L K := ⟨inferInstance,inferInstance⟩
  change (baseLift B K x ≫ pullback.fst _ _) (⊥ : PrimeSpectrum K) =
    (baseLift B K y ≫ pullback.fst _ _) (⊥ : PrimeSpectrum K) at h
  rw [baseLift_fst,baseLift_fst] at h
  obtain ⟨σ,hσ⟩ := descendConjugateMaps B.variety.hom x.toMul.left y.toMul.left
    (Over.w x.toMul) (Over.w y.toMul) h
  exact ⟨σ, Additive.toMul.injective (Over.OverMorphism.ext hσ)⟩
#print axioms descendOrbit
end Q484.HeightFull
