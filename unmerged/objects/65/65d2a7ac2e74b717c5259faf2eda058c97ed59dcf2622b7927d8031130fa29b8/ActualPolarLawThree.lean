import Q484.HeightFull.ActualPolarLawAffine
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actualPolarLawThree {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (P Q : C.pointsOver ℂ)
    (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (hq : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (hr : (-(P+Q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b) :
    let p := vectorOpenPoint C _ P hp
    let q := vectorOpenPoint C _ Q hq
    let r := vectorOpenPoint C _ (-(P+Q)) hr
    let s := actionPolarParam e b
    let w := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    ev p w ≠ 0 → ev q w ≠ 0 → ev r w ≠ 0 →
    ∃ (x y X Y : ℂ) (h : (markedShort g₂ g₃).Nonsingular x y)
      (k : (markedShort g₂ g₃).Nonsingular X Y),
      let R := -(WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some X Y k)
      y ≠ 0 ∧ Y ≠ 0 ∧ markedY R / 2 ≠ 0 ∧
      ev p s = -x/y ∧ ev p w = -1/y ∧ ev q s = -X/Y ∧ ev q w = -1/Y ∧
      ev r s = -markedX R / (markedY R / 2) := by
  intro p q r s w a b' c
  obtain ⟨x,y,h,hP,hy,hs,hw⟩ := actualPolarLawAffine e b u rep P hp a
  obtain ⟨X,Y,k,hQ,hY,ht,hv⟩ := actualPolarLawAffine e b u rep Q hq b'
  obtain ⟨z,Z,j,hR,hZ,hz,_⟩ := actualPolarLawAffine e b u rep (-(P+Q)) hr c
  rw [map_neg,map_add,hP,hQ] at hR
  refine ⟨x,y,X,Y,h,k,hy,hY,?_,hs,hw,ht,hv,?_⟩
  · rw [hR]
    simpa only [markedY,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] using hZ
  · rw [hR]
    simpa only [markedX,markedY,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] using hz

#print axioms actualPolarLawThree
end Q484.HeightFull
