import Q484.Katz.Entry77PureDoubleActual
import Q484.SingleCrystal.ChainRootActualAffine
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
theorem entry77PureDoubleAffine [IsEmpty I] (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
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
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂₁)
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, quasi (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, quasi (.inr (true,j)) = D₁.quasi)
    (hz₀ : ∀ j, (charts (.inr (false,j))).ζ = D₀.ζ)
    (hz₁ : ∀ j, (charts (.inr (true,j))).ζ = D₁.ζ)
    (s₀' : (charts (.inr (false,0))).S = D₀.S)
    (s₁' : (charts (.inr (true,0))).S = D₁.S)
    (x₀' : (charts (.inr (false,0))).X = D₀.X)
    (x₁' : (charts (.inr (true,0))).X = D₁.X)
    (y₀' : (charts (.inr (false,0))).Y = D₀.Y)
    (y₁' : (charts (.inr (true,0))).Y = D₁.Y)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F) :
    ChainDoubleInput P₀ Q hQ basis β₀ β idx Ω₀ Ω 0 0 charts periods imag g₂ Y
      W₀ W₁ (fun _ _ => 0) 0 φ₀ φ₁ (vector M₀ M₁ β₀ β (0 : E →+ (I → M₁.E.ambientPoints F)))
      tor (IsScalarTower.toAlgHom ℚ F ℂ) := by
  let ref := (bettiPointCast (bettiComplexEq W₀ F L)).toAddMonoidHom.comp d₀.exp
  let u := (bettiPointCast (bettiComplexEq W₁ F L)).toAddMonoidHom.comp d₁.exp
  have aff₀ : ∀ x, D₀.S x ≠ 0 → ∃ he, ref x = Point.some (D₀.X x) (D₀.Y x/2) he := by
    rw [← s₀',← x₀',← y₀']
    intro x hx
    obtain ⟨he,h⟩ := (data (.inr (false,0))).aff x hx
    exact ⟨he,(u₀ 0 x).symm.trans h⟩
  have aff₁ : ∀ x, D₁.S x ≠ 0 → ∃ he, u x = Point.some (D₁.X x) (D₁.Y x/2) he := by
    rw [← s₁',← x₁',← y₁']
    intro x hx
    obtain ⟨he,h⟩ := (data (.inr (true,0))).aff x hx
    exact ⟨he,(u₁ 0 x).symm.trans h⟩
  have onto₀ : Function.Surjective ref := (bettiPointCast (bettiComplexEq W₀ F L)).surjective.comp d₀.hexp
  have onto : Function.Surjective u := (bettiPointCast (bettiComplexEq W₁ F L)).surjective.comp d₁.hexp
  have zeros₀ : ∀ x, D₀.S x = 0 ↔ ref x = 0 := by
    intro x
    change D₀.S x = 0 ↔ bettiPointCast (bettiComplexEq W₀ F L) (d₀.exp x) = 0
    rw [map_eq_zero_iff _ (bettiPointCast (bettiComplexEq W₀ F L)).injective,d₀.exactness,hΛ₀,D₀.hz,D₀.exactness]
  have exactness : ∀ x, u x = 0 ↔ ∃ v, d₁.Λ v = x := by
    intro x
    change bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp x) = 0 ↔ _
    rw [map_eq_zero_iff _ (bettiPointCast (bettiComplexEq W₁ F L)).injective,d₁.exactness]
  have zeros : ∀ x, D₁.S x = 0 ↔ u x = 0 := by
    intro x
    rw [exactness,hΛ₁,D₁.hz,D₁.exactness]
  obtain ⟨ρ₀,hc₀,hcast₀⟩ := M₀.chainRootAxisCast D₀ g₃₀ φ₀ inj₀ compat₀ ref onto₀ aff₀ zeros₀
  obtain ⟨ρ₁,hc₁,hcast₁⟩ := M₁.chainRootAxisCast D₁ g₃₁ φ₁ inj compat₁ u onto aff₁ zeros
  exact entry77PureDoubleActual M₀ M₁ P₀ Q hQ basis idx g₂₀ g₃₀ g₂₁ g₃₁ β₀ β Ω₀ Ω Λ quasi blocks
    d₀ d₁ b₀ b₁ φ₀ φ₁ inj₀ inj cast₀ cast₁ he₀ he₁ match₀ match₁ charts periods data imag g₂ Y hi hg
    u₀ u₁ per₀ per₁ D₀ ρ₀ compat₀ (M₀.archDegree D₀) hcast₀ D₁ ρ₁ compat₁ (M₁.archDegree D₁) hcast₁
    hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ (fun x => (hc₀ x).symm) (fun x => (hc₁ x).symm) tor
#print axioms entry77PureDoubleAffine
end
end Q484.Katz
