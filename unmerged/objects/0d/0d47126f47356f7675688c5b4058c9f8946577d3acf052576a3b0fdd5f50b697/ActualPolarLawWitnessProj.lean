import Q484.HeightFull.ActualPolarLawWitnessProduct
import Q484.HeightFull.ActualPolarLawWitness
import Q484.HeightFull.ActualPolarLawProduct
import Q484.HeightFull.ActualPolarLawThree
import Q484.HeightFull.ActualPolarLawScheme
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open CategoryTheory.Limits
theorem actualPolarLawWitnessProj {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    (T : Over (Spec (.of K)))
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (sum : (h ≫ vectorOpenMap C _) * ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)) = 1) :
    ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∃ (P Q : C.pointsOver ℂ)
        (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hr : (-(P+Q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b),
        i ≫ f = vectorOpenPoint C _ P hp ∧ i ≫ g = vectorOpenPoint C _ Q hq ∧
        i ≫ h = vectorOpenPoint C _ (-(P+Q)) hr := by
  intro i
  let U := actionPolarOpen e b
  let P : C.pointsOver ℂ := Additive.ofMul ((i ≫ f) ≫ vectorOpenMap C U)
  let Q : C.pointsOver ℂ := Additive.ofMul ((i ≫ g) ≫ vectorOpenMap C U)
  have hr : (i ≫ h) ≫ vectorOpenMap C U = (-(P+Q)).toMul := by
    change (i ≫ h) ≫ vectorOpenMap C U =
      (((i ≫ f) ≫ vectorOpenMap C U) * ((i ≫ g) ≫ vectorOpenMap C U))⁻¹
    apply eq_inv_of_mul_eq_one_left
    rw [Category.assoc,Category.assoc,Category.assoc,← MonObj.comp_mul,
      ← MonObj.comp_mul,sum,MonObj.comp_one]
  have hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U := ((i ≫ f).left (⊥ : PrimeSpectrum ℂ)).property
  have hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U := ((i ≫ g).left (⊥ : PrimeSpectrum ℂ)).property
  have hn : (-(P+Q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U := by
    rw [← hr]
    exact ((i ≫ h).left (⊥ : PrimeSpectrum ℂ)).property
  exact ⟨P,Q,hp,hq,hn,vectorOpenPoint_unique C U P hp _ rfl,
    vectorOpenPoint_unique C U Q hq _ rfl,vectorOpenPoint_unique C U _ hn _ hr⟩
#print axioms actualPolarLawWitnessProj
end Q484.HeightFull
