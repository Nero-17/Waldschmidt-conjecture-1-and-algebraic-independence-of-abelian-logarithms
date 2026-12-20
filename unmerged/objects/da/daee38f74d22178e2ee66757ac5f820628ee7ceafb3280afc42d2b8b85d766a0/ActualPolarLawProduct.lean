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

theorem actualPolarLawProduct {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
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
    (∃ i : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev i s ≠ 0 ∧ ev i w ≠ 0 ∧ ev i t = 0 ∧
      ev i r = -ev i s ∧ ev i W = -ev i w) →
    (∃ j : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev j v ≠ 0) → z = r := by
  intro S D s t r w v W hw hv lead third first second
  apply actualPolarLawScheme T s w t v r W l c z A B hw hv lead third first second
  intro i
  obtain ⟨P,Q,hp,hq,hr,hf,hg,hh⟩ := proj i
  change ev (i ≫ f) D ≠ 0 → ev (i ≫ g) D ≠ 0 → ev (i ≫ h) D ≠ 0 → _
  rw [hf,hg,hh]
  intro nw nv nW
  obtain ⟨x,y,X,Y,m,n,hy,hY,hZ,hs,hw',ht,hv',hz⟩ :=
    actualPolarLawThree e b u rep P Q hp hq hr nw nv nW
  refine ⟨g₂,g₃,x,y,X,Y,m,n,(coeff i).1,(coeff i).2,hy,hY,hZ,?_⟩
  change ev (i ≫ f) S = _ ∧ ev (i ≫ f) D = _ ∧ ev (i ≫ g) S = _ ∧
    ev (i ≫ g) D = _ ∧ ev (i ≫ h) S = _
  rw [hf,hg,hh]
  exact ⟨hs,hw',ht,hv',hz⟩

#print axioms actualPolarLawProduct
end Q484.HeightFull
