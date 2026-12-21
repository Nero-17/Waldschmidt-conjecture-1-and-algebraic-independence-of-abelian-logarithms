import JYHeightActual

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Height.SegreChart
namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false

private theorem jaaSpecInverse {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ := by
  have h : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
      𝟙 (CommRingCat.of S) := by
    ext x
    exact e.apply_symm_apply x
  rw [← Spec.map_comp, h, Spec.map_id]

variable {ι : Type} (K : Type) [Field K] (i : ι)

def jaaAffineIso :
    (U K i : Scheme) ≅ Spec (.of (MvPolynomial {j : ι // j ≠ i} K)) :=
  standardChartIso K i ≪≫
    { hom := Spec.map (CommRingCat.ofHom (jyChartEquiv K i).toRingHom)
      inv := Spec.map (CommRingCat.ofHom (jyChartEquiv K i).symm.toRingHom)
      hom_inv_id := jaaSpecInverse (jyChartEquiv K i)
      inv_hom_id := jaaSpecInverse (jyChartEquiv K i).symm }

theorem jaaAffineIso_over :
    (jaaAffineIso K i).hom ≫ Spec.map (CommRingCat.ofHom
      (C : K →+* MvPolynomial {j : ι // j ≠ i} K)) =
    (standardChartIso K i).hom ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap ↥(grading ι K 0) (chartRing K i)).comp (constants ι K))) := by
  have hc : CommRingCat.ofHom (C : K →+* MvPolynomial {j : ι // j ≠ i} K) ≫
      CommRingCat.ofHom (jyChartEquiv K i).toRingHom =
      CommRingCat.ofHom ((algebraMap ↥(grading ι K 0) (chartRing K i)).comp
        (constants ι K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change jtChartMap K i (C c) = _
    rw [jtChartMap, eval₂Hom_C]
    rfl
  unfold jaaAffineIso
  rw [Iso.trans_hom, Category.assoc]
  change (standardChartIso K i).hom ≫ Spec.map
    (CommRingCat.ofHom (jyChartEquiv K i).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, hc]

theorem jaaAffineIso_sections :
    (jaaAffineIso K i).hom = (affine_U K i).isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (jtSectionMap K i)) := by
  change ((affine_U K i).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (sectionEquiv K i).toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (jyChartEquiv K i).toRingHom) = _
  rw [Category.assoc, ← Spec.map_comp]
  rfl

end
end Q484.Projection.ProjectiveChart
