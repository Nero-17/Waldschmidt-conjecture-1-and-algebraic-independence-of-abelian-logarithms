import Q484.HeightFull.DescendChartGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem descendPrepareProjection {R : Type} [CommRing R] (J : Type) [Finite J]
    {D X : Scheme.{0}}
    (a : D ⟶ Spec (.of R)) (proj : X ⟶ D) {I : Type} (V : I → D.Opens)
    (sur : Surjective (Sigma.desc (fun j => (V j).ι))) :
    let p := pullback.fst a (schemeTorus R J).hom
    (∀ j, ∃ chart : (p ⁻¹ᵁ V j).toScheme ⟶ X, IsPullback (p ∣_ V j) chart (V j).ι proj) →
    QuasiCompact proj ∧ LocallyOfFiniteType proj ∧
      Flat proj ∧ IsSeparated proj := by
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
  exact ⟨h₁,h₂,h₃,h₄⟩

#print axioms descendPrepareProjection
end Q484.HeightFull

