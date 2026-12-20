import Q484.AddChange.Pivot
import Q484.AddGraph.ChartGen

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem vectorPlaneOneToOne {I K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (x y : A.pointsOver F)
    (hx : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (eq : pivotRatios e i x hx = pivotRatios e i y hy) : x = y := by
  let p := MvPolynomial.aeval (R := K)
    (fun j : I => e.app (U K i) (sectionEquiv K i (ratio K i j)))
  have hp : (ambientEval _ x.toMul hx).comp p = (ambientEval _ y.toMul hy).comp p := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply,p,MvPolynomial.aeval_X]
    exact congrFun eq j
  have ev : ambientEval _ x.toMul hx = ambientEval _ y.toMul hy := by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := chartGen A.variety e he i a
    exact DFunLike.congr_fun hp b
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have aff := (affine_U K i).preimage e
  rw [← ambientEval_fromSpec _ x.toMul hx aff,← ambientEval_fromSpec _ y.toMul hy aff,ev]

#print axioms vectorPlaneOneToOne
end Q484.HeightFull
