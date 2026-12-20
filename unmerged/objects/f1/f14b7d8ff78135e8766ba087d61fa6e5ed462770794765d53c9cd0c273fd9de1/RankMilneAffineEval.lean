import Q484.AddChange.Pivot
import Q484.AddGraph.ChartGen
import Q484.Crystal.AffineChart

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Crystal
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {L K : Type} [Field L] [Field K] [Algebra L K]

open MvPolynomial in
private theorem rankMilneReduce {S : Type} [CommRing S] [Algebra L S] (v : Fin 3 → S)
    (f : MvPolynomial (Fin 3) L) :
    ∃ P : MvPolynomial Bool K, ∀ σ : S →ₐ[L] K, σ (v 2) = 1 →
      σ (aeval v f) = eval (fun i : Bool => σ (v (if i then 1 else 0))) P := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (algebraMap L K c),fun σ _ => ?_⟩
    rw [aeval_C, AlgHom.commutes, eval_C]
  | add f g hf hg =>
    obtain ⟨P,hP⟩ := hf
    obtain ⟨Q,hQ⟩ := hg
    refine ⟨P+Q,fun σ h => ?_⟩
    rw [map_add,map_add,map_add,hP σ h,hQ σ h]
  | mul_X f i hf =>
    obtain ⟨P,hP⟩ := hf
    fin_cases i
    · refine ⟨P * X false,fun σ h => ?_⟩
      rw [map_mul,map_mul,map_mul,hP σ h,aeval_X,eval_X]
    · refine ⟨P * X true,fun σ h => ?_⟩
      rw [map_mul,map_mul,map_mul,hP σ h,aeval_X,eval_X]
    · refine ⟨P,fun σ h => ?_⟩
      rw [map_mul,map_mul,hP σ h,aeval_X]
      change _ * σ (v 2) = _
      rw [h,mul_one]

variable {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    [IsClosedImmersion e] (he : e ≫ projection (Fin 3) L = A.variety.hom)

include he in
theorem rankMilneAffineEval (a : Γ(A.variety.left,e ⁻¹ᵁ U L 2)) :
    ∃ P : MvPolynomial Bool K, ∀ (y : A.pointsOver K)
      (hy : y.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2),
      ambientEval _ y.toMul hy a =
        MvPolynomial.eval (fun i : Bool => pivotRatios e 2 y hy (if i then 1 else 0)) P := by
  obtain ⟨f,rfl⟩ := chartGen A.variety e he 2 a
  obtain ⟨P,hP⟩ := rankMilneReduce (K:=K)
    (fun j : Fin 3 => e.app (U L 2) (sectionEquiv L 2 (ratio L 2 j))) f
  refine ⟨P,fun y hy => hP (ambientEval _ y.toMul hy) ?_⟩
  rw [ratio_diag,map_one,map_one,map_one]

include he in
theorem rankMilneAffineEvalIdentify {W : WeierstrassCurve.Affine K}
    (identify : A.pointsOver K → W.Point)
    (rep : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1])
    (a : Γ(A.variety.left,e ⁻¹ᵁ U L 2)) :
    ∃ P : MvPolynomial Bool K, ∀ (y : A.pointsOver K) x y' h
      (hy : y.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2),
      identify y = .some x y' h →
      ambientEval _ y.toMul hy a = MvPolynomial.eval (affineCoords W (identify y)) P := by
  obtain ⟨P,hP⟩ := rankMilneAffineEval (K:=K) e he a
  refine ⟨P,?_⟩
  intro y x y' h hy eq
  obtain ⟨_,hv⟩ := rep y x y' h eq
  rw [hP y hy,eq,hv]
  congr 1
  funext i
  cases i <;> rfl

#print axioms rankMilneAffineEval
#print axioms rankMilneAffineEvalIdentify
end Q484.HeightFull
