import Q484.HeightFull.ActualPolarLawVVVOdd
import Q484.HeightFull.ActualPolarLawLiftBoth
import Q484.HeightFull.ActualOriginCoordinateOdd
import Q484.HeightFull.ActualPolarLawVVV
import Q484.HeightFull.ActualPolarLawWitnessSingle
import Q484.HeightFull.ActualVectorAtlasCorrection
import Q484.HeightFull.ActualPolarLawSingleOpen
import Q484.HeightFull.ActualPolarLawWitnessProj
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
open ActualVectorAtlas
open Q484.Crystal
theorem actualPolarLawVVVCoordinates {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (j : T ⟶ C.variety ⨯ C.variety) [IsOpenImmersion j.left]
    (hf : j ≫ prod.fst = f ≫ vectorOpenMap C _)
    (hg : j ≫ prod.snd = g ≫ vectorOpenMap C _)
    (origin : ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, p ≫ j = prod.lift (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety) (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety))
    (sum : (h ≫ vectorOpenMap C _) * ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)) = 1) 
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (l : ℂ →+ C.pointsOver ℂ) (surj : Function.Surjective l)
    (period : PeriodPair) (kernel : ∀ z ∈ period.lattice, l z = 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1))
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    {X Y : ℂ → ℂ} (evenX : ∀ z ∉ period.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ period.lattice, Y (-z) = -Y z)
    (coord : ∀ z ∉ period.lattice, ∃ h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 (l z) h = ![X z,Y z / 2,1])
    (U : C.variety.left.Opens)
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (a : L.toScheme ⟶ T.left)
    (first : (a ≫ f.left) ≫ (actionPolarOpen e b).ι = L.ι ≫ pullback.fst C.variety.hom C.variety.hom)
    (second : (a ≫ g.left) ≫ (actionPolarOpen e b).ι = L.ι ≫ pullback.snd C.variety.hom C.variety.hom)
    (A B : Γ(T.left,⊤))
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
    w*(1-A*s*w-B*w^2) = s^3 →
    v*(1-A*t*v-B*v^2) = t^3 →
    let d := 1-A*s*(v+w)-B*(v^2+v*w+w^2)
    let n := t^2+t*s+s^2+A*v^2
    IsUnit (d * ((d^3+A*n^2*d+B*n^3) * (d^2-B*(w*d-n*s)^2))) →
    ∃ pos : L.toScheme ⟶ (actionPolarOpen e b).toScheme,
    pos ≫ (actionPolarOpen e b).ι = a ≫ ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)).left ∧
    ∃ (l c : Γ(T.left,⊤)) (patch : Correction U (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) L),
      patch.first = .inr (a ≫ f.left) ∧ patch.secondInput = .inr (a ≫ g.left) ∧
      w = l*s+c ∧ v = l*t+c ∧ (∃ y, patch.value = a.appTop c*y) ∧
      ∀ {R : Type} [CommRing R] (φ : Γ(L.toScheme,⊤) →+* R) (m i j k : R),
      φ (a.appTop c)*m = φ (a.appTop l) → φ (a.appTop s)*i = 1 →
      φ (a.appTop t)*j = 1 → φ (pos.appTop S)*k = 1 →
      φ patch.value = -m+k-i-j := by
  intro S D s t r w v W hs ht d n hu
  have odd := actualPivotOdd e l surj period kernel h₀ p₀ evenX oddY coord
  obtain ⟨nv,hv,ho⟩ := actualPolarLawLiftBoth e odd b he
  exact ⟨a ≫ h.left ≫ nv, actualPolarLawVVVOdd e b u rep hb T f g h j hf hg origin sum
    U L a first second nv hv ho A B coeff hs ht hu⟩

#print axioms actualPolarLawVVVCoordinates
end Q484.HeightFull
