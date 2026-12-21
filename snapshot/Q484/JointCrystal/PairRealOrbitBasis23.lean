import Q484.HeightFull.MarkedOrbitIdentify
import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Curve Q484.Main Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {S L Ω : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field Ω] [decΩ : DecidableEq Ω] [CharZero Ω] [Algebra L Ω] [Algebra Ω ℂ] [IsScalarTower L Ω ℂ]
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
local notation "W₁" => (fun i => markedShort (g₂ i) (g₃ i))
local notation "C₀" => (fun i => (((W₁ i).baseChange L).baseChange ℂ).toAffine)

theorem pairRealOrbitBasis23 [∀ i, (W₁ i).IsElliptic] [∀ i, (C₀ i).IsElliptic]
    [∀ i, IsClosedImmersion (M i).e]
    (he : ∀ i, (M i).e ≫ projection (Fin 3) L = (M i).A.variety.hom)
    (image : ∀ i, Set.range (M i).e = ↑(vectorCubicSet (W₁ i).a₄ (W₁ i).a₆))
    (u : ∀ i, (M i).A.pointsOver ℂ ≃+ (C₀ i).Point)
    (rep : ∀ i, ∀ y : (M i).A.pointsOver ℂ, ∃ P : ellipticTriple (C₀ i),
      tripleToAffine (C₀ i) P = u i y ∧
      ∃ (j : Fin 3) (hj : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ (M i).e) j),
        ∀ l, P.val l = P.val j * affineCoord (L := ℂ) (K := L) (I := Fin 3)
          (y.toMul.left ≫ (M i).e) j hj l) :
    ∃ b : ∀ i, (M i).A.pointsOver Ω ≃+ ((W₁ i).baseChange Ω).Point,
      ∀ i z x y h, b i z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ U L 2,
          pivotRatios (M i).e 2 z hy = ![x,y,1] := by
  have eqDec : decΩ = (fun a b : Ω => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst decΩ
  choose b compat using fun i => markedOrbitIdentify (A := (M i).A) (F := Ω)
    (M i).e (g₂ i) (g₃ i) (he i) (image i) (u i) (rep i)
  exact ⟨b,compat⟩

#print axioms pairRealOrbitBasis23
end Q484.JointCrystal
