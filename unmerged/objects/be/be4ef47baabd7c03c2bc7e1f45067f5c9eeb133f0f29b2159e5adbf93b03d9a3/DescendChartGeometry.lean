import Q484.HeightFull.ActionRankFlatProducts
import Q484.HeightFull.ActionRankOpenCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem descendChartLocal (W : MorphismProperty Scheme.{0})
    [W.IsStableUnderBaseChange] [W.RespectsIso] [IsZariskiLocalAtTarget W]
    {D P X : Scheme.{0}} (p : P ⟶ D) (proj : X ⟶ D)
    {I : Type} (V : I → D.Opens) (cover : ∀ y : D, ∃ j, y ∈ V j)
    (charts : ∀ j, ∃ chart : (p ⁻¹ᵁ V j).toScheme ⟶ X,
      IsPullback (p ∣_ V j) chart (V j).ι proj) (hp : W p) : W proj := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := W)
  intro y
  obtain ⟨j,hj⟩ := cover y
  obtain ⟨_,h⟩ := charts j
  refine ⟨V j,hj,?_⟩
  let e := h.isoPullback ≪≫ (isPullback_morphismRestrict proj (V j)).isoPullback.symm
  have he : e.hom ≫ (proj ∣_ V j) = p ∣_ V j := by
    unfold e
    rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,
      (isPullback_morphismRestrict proj (V j)).isoPullback_inv_fst]
    exact h.isoPullback_hom_fst
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := W) e.hom,he]
  exact MorphismProperty.of_isPullback (P := W) (isPullback_morphismRestrict p (V j)).flip hp

theorem descendChartGeometry {R : Type} [CommRing R] (J : Type) [Finite J]
    {D X M : Scheme.{0}} (u : D ⟶ M) [IsProper u] [Smooth u]
    (a : D ⟶ Spec (.of R)) (proj : X ⟶ D) {I : Type} (V : I → D.Opens)
    (sur : Surjective (Sigma.desc (fun j => (V j).ι))) :
    let p := pullback.fst a (schemeTorus R J).hom
    (∀ j, ∃ chart : (p ⁻¹ᵁ V j).toScheme ⟶ X, IsPullback (p ∣_ V j) chart (V j).ι proj) →
    QuasiCompact (proj ≫ u) ∧ LocallyOfFiniteType (proj ≫ u) ∧
      Flat (proj ≫ u) ∧ IsSeparated (proj ≫ u) := by
  intro p charts
  have cover : ∀ y : D, ∃ j, y ∈ V j := by
    intro y
    obtain ⟨j,hj⟩ := (actionRankSigmaCover _).mp sur y
    rw [Scheme.Opens.range_ι] at hj
    exact ⟨j,hj⟩
  have ht : LocallyOfFiniteType (schemeTorus R J).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    apply HasRingHomProperty.Spec_iff.mpr
    change (algebraMap R (torusRing R J)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hc : QuasiCompact (schemeTorus R J).hom := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    infer_instance
  have hs : IsSeparated (schemeTorus R J).hom := by
    change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    infer_instance
  have : Flat (Over.mk (𝟙 (Spec (.of R)))).hom := by
    change Flat (𝟙 (Spec (.of R)))
    infer_instance
  have hf := (actionRankFlatProducts (Over.mk (𝟙 (Spec (.of R)))) J).2.2
  have h₁ := descendChartLocal (@QuasiCompact) p proj V cover charts (by unfold p; infer_instance)
  have h₂ := descendChartLocal (@LocallyOfFiniteType) p proj V cover charts (by unfold p; infer_instance)
  have h₃ := descendChartLocal (@Flat) p proj V cover charts (by unfold p; infer_instance)
  have h₄ := descendChartLocal (@IsSeparated) p proj V cover charts (by unfold p; infer_instance)
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

#print axioms descendChartGeometry
end Q484.HeightFull
