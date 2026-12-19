import Q484.HeightComplex.RankArchAff
import Q484.HeightComplex.RankArchAffEquiv
import Q484.HeightFull.RankArchChosenGalois
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
variable (g₂ g₃ : L)
local notation "W₁" => (markedShort g₂ g₃)
local notation "C₀" => (((W₁).baseChange L).baseChange ℂ).toAffine
attribute [local instance] weierstrassKernelAction
variable {K : Type} [Field K] [CharZero K] [Algebra L K] [Algebra K ℂ] [IsScalarTower L K ℂ]
    [IsAlgClosed K] [IsGalois L K]
theorem rankArchChosenField [(W₁).IsElliptic] [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (W₁).a₄ (W₁).a₆))
    (u : A.pointsOver ℂ ≃+ (C₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple C₀, tripleToAffine C₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φ₀ : A.points →+ (W₁).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) :
    (∀ {F : Type} [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ],
    ∃ aff : A.pointsOver F →+ ((W₁).baseChange F).Point, Function.Injective aff ∧
    (∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedX (φ₀ a))) ∧
    (∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedY (φ₀ a))) ∧
    (∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])) ∧
    ∃ identify : A.pointsOver K ≃+ ((W₁).baseChange K).Point,
    (∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) ∧
    (∀ a, identify (restrictPoints A.variety (fieldPointArrow L K) a) = weierstrassBasePoint W₁ K (φ₀ a)) ∧
    ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W₁ K l.val) y, identify (g • y) = g • identify y := by
  obtain ⟨identify,base,compatK⟩ := rankArchAffEquiv (A:=A) (F:=K) e g₂ g₃ he image u rep φ₀ inj₀ compat₀
  refine ⟨?_,identify,compatK,base,?_⟩
  · intro F _ _ _ _ _
    exact rankArchAff (A:=A) (F:=F) e g₂ g₃ he image u rep φ₀ inj₀ compat₀
  · exact rankArchChosenKernel e W₁ identify compatK

#print axioms rankArchChosenField
end Q484.HeightFull
