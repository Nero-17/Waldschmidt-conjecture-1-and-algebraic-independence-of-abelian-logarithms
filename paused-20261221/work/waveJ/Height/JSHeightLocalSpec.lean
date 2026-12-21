import JMHeightClosed
import Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Height.SegreChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false

private theorem spec_inverse {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ := by
  have h : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
      𝟙 (CommRingCat.of S) := by
    ext x
    exact e.apply_symm_apply x
  rw [← Spec.map_comp, h, Spec.map_id]

noncomputable def standardChartIso
    {ι : Type} (K : Type) [Field K] (i : ι) :
    (U K i : Scheme) ≅ Spec (.of (chartRing K i)) :=
  (affine_U K i).isoSpec ≪≫
    { hom := Spec.map (CommRingCat.ofHom (sectionEquiv K i).toRingHom)
      inv := Spec.map (CommRingCat.ofHom (sectionEquiv K i).symm.toRingHom)
      hom_inv_id := spec_inverse (sectionEquiv K i)
      inv_hom_id := spec_inverse (sectionEquiv K i).symm }

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  (K : Type) [Field K] (a : I) (b : J)

theorem chartSpec_projective
    (chartEquiv : chartRing K (a,b) ≃+* MvPolynomial {ij : I × J // ij ≠ (a,b)} K) :
    ∃ g : Spec (.of (MvPolynomial
        ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K)) ⟶ (U K (a,b) : Scheme),
      IsClosedImmersion g ∧
      g ≫ (standardChartIso K (a,b)).hom =
        chartSpec K a b ≫ Spec.map (CommRingCat.ofHom chartEquiv.toRingHom) := by
  let e : Spec (.of (MvPolynomial {ij : I × J // ij ≠ (a,b)} K)) ≅
      Spec (.of (chartRing K (a,b))) :=
    { hom := Spec.map (CommRingCat.ofHom chartEquiv.toRingHom)
      inv := Spec.map (CommRingCat.ofHom chartEquiv.symm.toRingHom)
      hom_inv_id := spec_inverse chartEquiv
      inv_hom_id := spec_inverse chartEquiv.symm }
  let d := e ≪≫ (standardChartIso K (a,b)).symm
  haveI : IsClosedImmersion d.hom := by infer_instance
  refine ⟨chartSpec K a b ≫ d.hom, ?_, ?_⟩
  · infer_instance
  · change (chartSpec K a b ≫ e.hom ≫ (standardChartIso K (a,b)).inv) ≫
        (standardChartIso K (a,b)).hom = chartSpec K a b ≫ e.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
end Q484.Height.SegreChart

