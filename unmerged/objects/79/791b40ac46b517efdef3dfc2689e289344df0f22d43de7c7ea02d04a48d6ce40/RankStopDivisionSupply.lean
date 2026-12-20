import Q484.HeightFull.RankStopSupply
import Q484.HeightFull.RankStopSupplyNorm
import Q484.Local.FullBall
import Q484.Upper.Tower
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Height Q484.HeightGrid Q484.Main Q484.Curve
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L K : Type} [Field L] [NumberField L] [Algebra L ℂ]

    [Field K] [CharZero K] [Algebra L K] [Algebra K ℂ] [IsScalarTower L K ℂ]
    {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L)
local notation "W₀" => (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine

open Q484.Upper Q484.Division NumberField IsDedekindDomain
noncomputable local instance (priority := high) rankDivSupplyDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)

attribute [-instance] IntermediateField.instSMulSubtypeMem in
theorem rankStopDivisionSupply [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point)
    (affData : ∀ {F : Type} [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ],
      ∃ aff : A.pointsOver F →+ ((markedShort g₂ g₃).baseChange F).Point, Function.Injective aff ∧
      (∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedX (φ₀ a))) ∧
      (∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedY (φ₀ a))) ∧
      (∀ z x y h, aff z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]))
    (identify : A.pointsOver K ≃+ Point ((markedShort g₂ g₃).baseChange K))
    (compatK : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point) 
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [IsAlgClosed Cp]
    [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (F : IntermediateField L K) [FiniteDimensional L F]
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M) :
    let moveK := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let exp := moveK.symm.toAddMonoidHom.comp proj
    letI : NumberField F := towerNumberField L F
    ∀ (σF : F →ₐ[ℚ] ℂ),
      letI : Algebra F ℂ := σF.toRingHom.toAlgebra
      ∀ [IsScalarTower L F ℂ],
    let σ := algebraMap L F
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    ∃ (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (_ : Function.Injective aff)
    (_ : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (_ : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (_ : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (_ : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (_ : complexBallApproximation F)
    (ψF : Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (ψK : Point (((markedShort g₂ g₃).baseChange K).baseChange ℂ) ≃+ A.pointsOver ℂ),
    (∀ x, ψF (complexPointEmbedding (markedShort g₂ g₃) F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x) ∧
    (∀ x, ψK (complexPointEmbedding (markedShort g₂ g₃) K (identify x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L K ℂ)) x) ∧
    ∀ z, ψF (uni z) = ψK (exp z) := by
  intro moveK exp
  letI : NumberField F := towerNumberField L F
  intro σF
  letI : Algebra F ℂ := σF.toRingHom.toAlgebra
  intro tower
  obtain ⟨aff,inj,hx,hy,compat,ψF,ψK,cF,cK,hproj⟩ :=
    rankStopSupply (F:=F) e g₂ g₃ u rep φ₀ affData identify compatK proj
  obtain ⟨embedP,norm⟩ := rankStopSupplyNorm F prime place Cp
  exact ⟨aff,inj,hx,hy,compat,embedP,norm,fw F,ψF,ψK,cF,cK,hproj⟩

#print axioms rankStopDivisionSupply
end Q484.HeightFull
