import JMapSevenN6ChartAlgebraTransport
import Q484.Projection.TotalAlgebra
open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart MvPolynomial
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000

private theorem n6_original_scalar {K I : Type} [Field K]
    (Y : Over (Spec (.of K))) (f : Y.left ⟶ space I K)
    (hf : f ≫ projection I K = Y.hom) (i : I) (hV : IsAffineOpen (f ⁻¹ᵁ U K i))
    (a : K) :
    f.app (U K i) (chartEquiv K i (C a)) =
      algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i) a := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (affine_U K i) hV le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  have he : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp C) ≫ f.app (U K i) =
      CommRingCat.ofHom (algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← chart_projection, ← Category.assoc (affine_U K i).isoSpec.inv]
    change Spec.map (f.app (U K i)) ≫ (affine_U K i).fromSpec ≫ projection I K = _
    rw [← Category.assoc (Spec.map (f.app (U K i))), h, Category.assoc, hf]
    exact sectionAlgebra_fromSpec (A := Y) _ hV
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

private theorem n6_transport_scalar {K : Type} [Field K]
    (Y : Over (Spec (.of K))) {V W : Y.left.Opens} (h : V = W) (a : K) :
    n6ChartTransport h (algebraMap K Γ(Y.left,V) a) = algebraMap K Γ(Y.left,W) a := by
  subst W
  rfl

theorem n6ChartScalarCompatibility {K I : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) (π : Y.left ⟶ space (Option (Fin g)) K)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (he : e ≫ projection I K = Y.hom)
    (hπ : π ≫ projection (Option (Fin g)) K = Y.hom)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (hV : IsAffineOpen (e ⁻¹ᵁ U K i)) :
    let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
      ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
    hV.isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left,e ⁻¹ᵁ U K i))) ∧
    (∀ a : K, n6ChartTransport first
      (π.app (U K none) (sectionEquiv K none (ProjectiveChart.scalar K none a))) =
        e.app (U K i) (chartEquiv K i (C a))) ∧
    sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i) =
      (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra := by
  intro q
  have hp : IsAffineOpen (π ⁻¹ᵁ U K none) := first.symm ▸ hV
  have scalar (a : K) : n6ChartTransport first
      (π.app (U K none) (chartEquiv K none (C a))) = algebraMap K Γ(Y.left,e ⁻¹ᵁ U K i) a :=
    (congrArg (n6ChartTransport first) (n6_original_scalar Y π hπ none hp a)).trans
      (n6_transport_scalar Y first a)
  refine ⟨?_,?_,?_⟩
  · have h := sectionAlgebra_fromSpec (A := Y) _ hV
    rw [IsAffineOpen.fromSpec, Category.assoc] at h
    exact h
  · intro a
    rw [← chartEquiv_C]
    exact (scalar a).trans (n6_original_scalar Y e he i hV a).symm
  · apply Algebra.algebra_ext
    intro a
    symm
    change n6ChartTransport first (π.app (U K none)
      (chartEquiv K none (rename (n6ChartIndex g) (C a)))) = _
    rw [rename_C]
    exact scalar a

#print axioms n6ChartScalarCompatibility
end Q484.Projection
