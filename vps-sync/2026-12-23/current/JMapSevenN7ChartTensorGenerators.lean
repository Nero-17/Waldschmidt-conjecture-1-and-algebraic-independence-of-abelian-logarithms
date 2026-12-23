import Q484.AddGraph.ChartGen
import Q484.Rank.BaseReduced
import Mathlib.RingTheory.Extension.Generators

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped TensorProduct
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

private theorem n7TensorChartSmooth {K : Type} [Field K] (A : AbelianVariety K)
    (U : A.variety.left.Opens) (hU : IsAffineOpen U) :
    Algebra.Smooth K Γ(A.variety.left,U) := by
  have hs : AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,U)))) := by
    rw [← sectionAlgebra_fromSpec (A := A.variety) U hU]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

private theorem n7TensorGeneratorsAux {K B I : Type} [Field K] [CommRing B]
    [Algebra K B] [Algebra.Smooth K B] [Fintype I]
    (M : Type) [Field M] [Algebra K M] (d : I → B)
    (hd : Function.Surjective (MvPolynomial.aeval (R := K) d)) :
    Algebra.FiniteType M (M ⊗[K] B) ∧ _root_.IsReduced (M ⊗[K] B) ∧
      Function.Surjective (MvPolynomial.aeval (R := M)
        (fun k => (1 : M) ⊗ₜ[K] d k)) := by
  let G : Algebra.Generators K B I := Algebra.Generators.ofSurjective d hd
  have gen : Function.Surjective (MvPolynomial.aeval (R := M)
      (fun k => (1 : M) ⊗ₜ[K] d k)) :=
    (Algebra.Generators.baseChange M G).aeval_val_surjective
  exact ⟨Algebra.FiniteType.of_surjective _ gen,
    Q484.Rank.reduced_smooth_field M (M ⊗[K] B), gen⟩

/-- Base change of the original affine coordinates, for any extension field
and in particular for the intermediate field of the contraction radius. -/
theorem n7ChartTensorGenerators {K : Type} [Field K] (M : Type) [Field M]
    [Algebra K M] (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    Algebra.FiniteType M (M ⊗[K] Γ(A.variety.left,f ⁻¹ᵁ U K j)) ∧
    _root_.IsReduced (M ⊗[K] Γ(A.variety.left,f ⁻¹ᵁ U K j)) ∧
    Function.Surjective (MvPolynomial.aeval (R := M)
      (fun k => (1 : M) ⊗ₜ[K] d k)) := by
  intro d
  letI : Algebra.Smooth K Γ(A.variety.left,f ⁻¹ᵁ U K j) :=
    n7TensorChartSmooth A _ ((affine_U K j).preimage f)
  exact n7TensorGeneratorsAux (K := K) M d (Q484.AddGraph.chartGen A.variety f hproj j)

#print axioms n7ChartTensorGenerators
end Q484.PackSeven
