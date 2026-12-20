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

theorem actualPolarLawWitnessProduct {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (O₁ O₂ : C.variety.left.Opens)
    (ho₁ : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₁)
    (ho₂ : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₂)
    (first : ∀ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₁ →
      ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, ∃ hy hzero hn,
        p ≫ f = vectorOpenPoint C _ y hy ∧ p ≫ g = vectorOpenPoint C _ (0 : C.pointsOver ℂ) hzero ∧
        p ≫ h = vectorOpenPoint C _ (-y) hn)
    (second : ∀ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₂ →
      ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, ∃ hy, p ≫ g = vectorOpenPoint C _ y hy) 
    (proj : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∃ (P Q : C.pointsOver ℂ)
        (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
        (hr : (-(P+Q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b),
        i ≫ f = vectorOpenPoint C _ P hp ∧ i ≫ g = vectorOpenPoint C _ Q hq ∧
        i ≫ h = vectorOpenPoint C _ (-(P+Q)) hr)
    (l c z A B : Γ(T.left,⊤))
    (coeff : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i A = (markedShort g₂ g₃).a₄ ∧ ev i B = (markedShort g₂ g₃).a₆) :
    let S := actionPolarParam e b
    let D := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let s := f.left.appTop S
    let t := g.left.appTop S
    let r := h.left.appTop S
    let w := f.left.appTop D
    let v := g.left.appTop D
    let W := h.left.appTop D
    w = l*s+c → v = l*t+c →
    IsUnit (1+A*l^2+B*l^3) →
    (1+A*l^2+B*l^3)*(s+t+z) + (2*A*l*c+3*B*l^2*c) = 0 →
    z = r := by
  intro S D s t r w v W hw hv lead third
  obtain ⟨hfirst,hsecond⟩ := actualPolarLawWitness e b u rep hb T f g h O₁ O₂ ho₁ ho₂ first second
  exact actualPolarLawProduct e b u rep T f g h proj l c z A B coeff hw hv lead third hfirst hsecond
#print axioms actualPolarLawWitnessProduct
end Q484.HeightFull
