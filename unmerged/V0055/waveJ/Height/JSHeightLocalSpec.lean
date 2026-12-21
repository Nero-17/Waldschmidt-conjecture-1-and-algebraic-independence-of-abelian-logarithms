import JMHeightClosed
import Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Height.SegreChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false

noncomputable def standardChartIso
    {ι : Type} (K : Type) [Field K] (i : ι) :
    (U K i : Scheme) ≅ Spec (.of (chartRing K i)) :=
  (affine_U K i).isoSpec ≪≫
    { hom := Spec.map (CommRingCat.ofHom (sectionEquiv K i).toRingHom)
      inv := Spec.map (CommRingCat.ofHom (sectionEquiv K i).symm.toRingHom)
      hom_inv_id := by rw [← Spec.map_comp]; simp
      inv_hom_id := by rw [← Spec.map_comp]; simp }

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
      hom_inv_id := by rw [← Spec.map_comp]; simp
      inv_hom_id := by rw [← Spec.map_comp]; simp }
  refine ⟨chartSpec K a b ≫ e.hom ≫ (standardChartIso K (a,b)).inv, inferInstance, ?_⟩
  simp [e]
end Q484.Height.SegreChart

