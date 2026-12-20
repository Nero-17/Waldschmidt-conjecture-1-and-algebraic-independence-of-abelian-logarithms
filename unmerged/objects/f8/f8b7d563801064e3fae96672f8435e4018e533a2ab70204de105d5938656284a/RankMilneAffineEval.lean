import Q484.AddChange.Pivot
import Q484.AddGraph.ChartGen


namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000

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
      rw [map_mul,map_mul,map_mul,hP σ h,aeval_X,eval_X] <;> rfl
    · refine ⟨P * X true,fun σ h => ?_⟩
      rw [map_mul,map_mul,map_mul,hP σ h,aeval_X,eval_X] <;> rfl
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

#print axioms rankMilneAffineEval
end Q484.HeightFull

