import Q484.HeightFull.ActualComplexTestPolar
import Q484.HeightFull.ActualPolarLawParam
import Q484.HeightFull.MarkedUnitPointSlope
import Q484.HeightFull.ActualPolarLawWitness
import Q484.HeightFull.ActualPolarLawAffine
import Q484.HeightFull.DescendDense
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

open ActualVectorAtlas
include rep in
theorem actualComplexTestCoordinates [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (P : C.pointsOver ℂ)
    (hp : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ ((e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b : C.variety.left.Opens)) :
    let x := markedX (u P)
    let y := markedY (u P) / 2
    let s := polarCoordinate (V := actionPolarOpen e b) (actionPolarParam e b) P.toMul.left
    let w := polarCoordinate (V := actionPolarOpen e b)
      ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)) P.toMul.left
    P ≠ 0 ∧ y ≠ 0 ∧ s ≠ 0 ∧ w ≠ 0 ∧ s = -x/y ∧ w = -1/y := by
  intro x y s w
  obtain ⟨hn,hs,hw⟩ := (actualComplexTestPolar e b u rep hb).2.2 P hp
  obtain ⟨X,Y,h,he,hy,es,ew⟩ := actualPolarLawAffine e b u rep P hp.2 hw
  let p := vectorOpenPoint C (actionPolarOpen e b) P hp.2
  have read (z : Γ((actionPolarOpen e b).toScheme,⊤)) :
      polarCoordinate (V := actionPolarOpen e b) z P.toMul.left = ev p z := by
    have fac : p.left ≫ (actionPolarOpen e b).ι = P.toMul.left :=
      congrArg (fun q => q.left) (vectorOpenPoint_fac C _ P hp.2)
    rw [← fac,← polarCoordinate_read]
    rfl
  have ey : y = Y := by
    unfold y
    rw [he]
    simp only [markedY,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
  have ex : x = X := by
    unfold x
    rw [he]
    rfl
  unfold s w
  rw [read,read,ey,ex]
  exact ⟨hn,hy,hs,hw,es,ew⟩
#print axioms actualComplexTestCoordinates
end Q484.HeightFull
