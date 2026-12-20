import Q484.Katz.Entry77PureDouble
import Q484.SingleCrystal.ChainRootAxisLaw
import Q484.SingleCrystal.ChainDoubleBetti
open Q484.Readout
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [Field F] [Algebra K F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₀ M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₀.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
open Q484.Height.MarkedUnit
open Q484.Local AlgebraicGeometry Q484.AddChange Q484.Projection.ProjectiveChart
variable (g₂₀ g₃₀ g₂₁ g₃₁ : K)
local notation "W₀" => (markedShort g₂₀ g₃₀)
local notation "W₁" => (markedShort g₂₁ g₃₁)
theorem entry77PureDoubleActual [IsEmpty I] (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    [Normal K F] [IsGalois F L] [Normal K L]
    (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W₁ L)
    (b₀ : M₀.A.pointsOver L ≃+ Point ((W₀).baseChange L))
    (b₁ : M₁.A.pointsOver L ≃+ Point ((W₁).baseChange L))
    (φ₀ : A₀ →+ Point ((W₀).baseChange F)) (φ₁ : A₁ →+ Point ((W₁).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj : Function.Injective φ₁)
    (cast₀ : ∀ y, Point.map (W' := W₀) (IsScalarTower.toAlgHom K F L) (φ₀ y) = b₀ (towerPoints K F L M₀.A.variety y))
    (cast₁ : ∀ y, Point.map (W' := W₁) (IsScalarTower.toAlgHom K F L) (φ₁ y) = b₁ (towerPoints K F L M₁.A.variety y))
    (he₀ : ∀ (g : F ≃ₐ[K] F) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (match₀ : ∀ y, β₀ y = d₀.basis N (NeZero.ne _) (torsionProjection N
      (b₀.toAddMonoidHom.comp (towerPoints K F L M₀.A.variety)) y))
    (match₁ : ∀ y, β y = d₁.basis N (NeZero.ne _) (torsionProjection N
      (b₁.toAddMonoidHom.comp (towerPoints K F L M₁.A.variety)) y))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve W₀ W₁ i) F)
    (imag : K) (g₂ : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g₂ i) = (charts i).g₂)
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = bettiPointCast (bettiComplexEq W₀ F L) (d₀.exp x))
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp x))
    (per₀ : ∀ j, Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Λ (.inr (true,j)) = d₁.Λ)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c g₂₀)
    (ρ₀ : M₀.A.pointsOver ℂ ≃+ Point (((W₀).baseChange F).baseChange ℂ))
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (deg₀ : M₀.E.degree = 1)
    (hcast₀ : ∀ y, ρ₀ (restrictPoints M₀.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding W₀ F (φ₀ y))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂₁)
    (ρ₁ : M₁.A.pointsOver ℂ ≃+ Point (((W₁).baseChange F).baseChange ℂ))
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (deg₁ : M₁.E.degree = 1)
    (hcast₁ : ∀ y, ρ₁ (restrictPoints M₁.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding W₁ F (φ₁ y))
    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, quasi (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, quasi (.inr (true,j)) = D₁.quasi)
    (hz₀ : ∀ j, (charts (.inr (false,j))).ζ = D₀.ζ)
    (hz₁ : ∀ j, (charts (.inr (true,j))).ζ = D₁.ζ)
    (hc₀ : ∀ x, bettiPointCast (bettiComplexEq W₀ F L) (d₀.exp x) = ρ₀ (D₀.projC x))
    (hc₁ : ∀ x, bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp x) = ρ₁ (D₁.projC x))
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F) :
    ChainDoubleInput P₀ Q hQ basis β₀ β idx Ω₀ Ω 0 0 charts periods imag g₂ Y
      W₀ W₁ (fun _ _ => 0) 0 φ₀ φ₁ (vector M₀ M₁ β₀ β (0 : E →+ (I → M₁.E.ambientPoints F)))
      tor (IsScalarTower.toAlgHom ℚ F ℂ) := by
  let expV : ∀ i : Idx, (ℂ × ℂ) →+ (row M₀ M₁ i).E.ambientPoints ℂ := fun i => match i with
      | .inl _ => D₁.expV
      | .inr (false,_) => D₀.expV
      | .inr (true,_) => D₁.expV
  let sectionV : ∀ i : Idx, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → (row M₀ M₁ i).E.ambientPoints ℂ := fun i => match i with
      | .inl _ => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ₁.symm x)
      | .inr (false,_) => fun x => vectorLocalAtZero M₀.E M₀.e M₀.s (ρ₀.symm x)
      | .inr (true,_) => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ₁.symm x)
  let inc : ∀ i : Idx, ℂ →+ (row M₀ M₁ i).E.ambientPoints ℂ := fun i => match i with
      | .inl _ => vectorPairMap M₁.E (algebraMap K ℂ) (fun _ => M₁.c)
      | .inr (false,_) => vectorPairMap M₀.E (algebraMap K ℂ) (fun _ => M₀.c)
      | .inr (true,_) => vectorPairMap M₁.E (algebraMap K ℂ) (fun _ => M₁.c)
  refine entry77PureDouble M₀ M₁ P₀ Q hQ basis idx β₀ β Ω₀ Ω Λ quasi blocks W₀ W₁ φ₀ φ₁
    charts periods data imag g₂ Y hi hg ?_ ?_ inj₀ inj he₀ he₁ expV sectionV inc ?_ ?_ ?_
    (fun _ => M₀.chainRootPureAxis D₀ g₃₀ φ₀ inj₀ compat₀ deg₀ ρ₀ hcast₀ β₀)
    (fun _ => M₁.chainRootPureAxis D₁ g₃₁ φ₁ inj compat₁ deg₁ ρ₁ hcast₁ β) tor
  · intro j v
    rw [u₀,per₀]
    exact windowBettiPeriod W₀ M₀.A.variety b₀ d₀ β₀ match₀ φ₀ cast₀ v
  · intro j v
    rw [u₁,per₁]
    exact windowBettiPeriod W₁ M₁.A.variety b₁ d₁ β match₁ φ₁ cast₁ v
  · rintro (i | ⟨(_ | _),j⟩)
    · exact isEmptyElim i
    · exact D₀.vertical
    · exact D₁.vertical
  · rintro (i | ⟨(_ | _),j⟩)
    · exact isEmptyElim i
    · rw [hz₀]
      exact (M₀.chainRootAxisLaw D₀ g₃₀ ρ₀ (data (.inr (false,j))).u
        (fun x => (u₀ j x).trans (hc₀ x))).2.1
    · rw [hz₁]
      exact (M₁.chainRootAxisLaw D₁ g₃₁ ρ₁ (data (.inr (true,j))).u
        (fun x => (u₁ j x).trans (hc₁ x))).2.1
  · rintro (i | ⟨(_ | _),j⟩)
    · exact isEmptyElim i
    · rw [per₀,hΛ₀,hq₀]
      exact D₀.periodV
    · rw [per₁,hΛ₁,hq₁]
      exact D₁.periodV
#print axioms entry77PureDoubleActual
end
end Q484.Katz
