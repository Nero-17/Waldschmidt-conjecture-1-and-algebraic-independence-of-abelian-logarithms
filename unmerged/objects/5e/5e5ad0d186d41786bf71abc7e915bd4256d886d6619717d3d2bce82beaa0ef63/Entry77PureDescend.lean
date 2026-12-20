import Q484.Katz.Entry77PurePrice
import Q484.SingleCrystal.ChainWindowDescend
import Q484.SingleCrystal.ChainPivotDescend
open CategoryTheory Q484.Readout
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.SingleCrystal Q484.Mixed
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency true

open Q484.Height.SigmaPeriods
theorem entry77PureDescend [IsEmpty I] [Finite (PairIndex I)] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    {D : Type} [Field D] [Algebra K D] [DecidableEq D]
    [CharZero D] [IsAlgClosed D] [IsGalois K D] [IsAlgClosure K D] [Algebra.IsAlgebraic ℚ D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (b₀ : M₀.A.pointsOver D ≃+ Point ((markedShort (g₂ false) (g₃ false)).baseChange D))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₀ : letI := weierstrassAction (markedShort (g₂ false) (g₃ false)) D
           ∀ (g : D ≃ₐ[K] D) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (g : Idx → K) (yc : ∀ i, Labels WindowLabels i → K) (imag : K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (Dchart.chart i).g₂)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (aff : ∀ z, D₁.S z ≠ 0 → ∃ he, d₁.exp z = Point.some (D₁.X z) (D₁.Y z/2) he)
    (per₀ : ∀ j, Dchart.Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Dchart.Λ (.inr (true,j)) = d₁.Λ)
    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, Dchart.η (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, Dchart.η (.inr (true,j)) = D₁.quasi)
    (hz₀ : ∀ j, (Dchart.chart (.inr (false,j))).ζ = D₀.ζ)
    (hz₁ : ∀ j, (Dchart.chart (.inr (true,j))).ζ = D₁.ζ)
    (s₀' : (Dchart.chart (.inr (false,0))).S = D₀.S)
    (s₁' : (Dchart.chart (.inr (true,0))).S = D₁.S)
    (x₀' : (Dchart.chart (.inr (false,0))).X = D₀.X)
    (x₁' : (Dchart.chart (.inr (true,0))).X = D₁.X)
    (y₀' : (Dchart.chart (.inr (false,0))).Y = D₀.Y)
    (y₁' : (Dchart.chart (.inr (true,0))).Y = D₁.Y)
    (compat₀ : ∀ z x y h, b₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, b₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (data : ∀ i, WindowChart (Dchart.chart i) (Dchart.periods i) (Dchart.Λ i) (Dchart.η i) i
      (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) D)
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = d₀.exp x)
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = d₁.exp x) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
      Entry77PointPrice (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        M₀.A M₁.A d₀ d₁ b₀ b₁ p place Dchart g yc imag Csample := by
  refine entry77PurePrice (I:=I) L M integral g₂ g₃ eq₂ eq₃ M₀ M₁ p hpn family₀ family₁ d₀ d₁ b₀ b₁
    hb₀ hb₁ place heq Dchart g yc imag hi hg D₀ D₁ aff per₀ per₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁
    s₀' s₁' x₀' x₁' y₀' y₁' ?_
  intro F _ _
  letI : NumberField F := towerNumberField K F
  letI : IsScalarTower ℚ K F := by infer_instance
  letI : IsGalois K F := towerGalois K F
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  letI : DecidableEq ↥F := Classical.typeDecidableEq _
  intro φ₀ φ₁ cast₀ cast₁
  refine ⟨chainPivotDescend M₀ _ b₀ φ₀ cast₀ compat₀,chainPivotDescend M₁ _ b₁ φ₁ cast₁ compat₁,
    fun i => (data i).descend ↥F,?_,?_⟩
  · intro j x
    exact ((data (.inr (false,j))).descend_u ↥F x).trans (congrArg _ (u₀ j x))
  · intro j x
    exact ((data (.inr (true,j))).descend_u ↥F x).trans (congrArg _ (u₁ j x))
#print axioms entry77PureDescend
end Q484.Katz
