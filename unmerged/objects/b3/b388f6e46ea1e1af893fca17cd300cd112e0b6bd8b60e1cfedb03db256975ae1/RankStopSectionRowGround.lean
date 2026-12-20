import Q484.HeightFull.RankStopSectionWindowGround
import Q484.HeightFull.RankStopSectionRowJoin
open CategoryTheory Q484.Readout
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 900000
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
open Q484.Scales Filter
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option pp.proofs false
set_option backward.isDefEq.respectTransparency true
open Q484.PositiveSection Q484.CompareFull Q484.Arch Q484.QuantTheta Q484.CompareFull.Split Q484.AddSection Q484.AddGraph Q484.ChartPhysical Q484.FourierCut Q484.Smooth Q484.Mixed Q484.Signed.Direct Q484.ReceivingFull Q484.Main Q484.Signed Q484.Criterion Q484.HeightDisk
open Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
theorem rankStopSectionRowGround {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (M₁ : ManyNodeVectorModel K) (deg : M₁.E.degree = 1)
    (marks : I → M₁.A.points) (mult : ℕ) (b : I → K)
    (ind : LinearIndependent ℤ (fun i => mult • marks i))
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ M₁.A.points) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, M₁.A.points → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    (data : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)))
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (betti : CurveBetti (markedShort (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216))) D)
    (hΛ : betti.Λ = data.Λ)
    (aff : ∀ z, data.S z ≠ 0 → ∃ he, betti.exp z = Point.some (data.X z) (data.Y z/2) he)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216))).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216))) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ Rvec : I → M₁.E.points,
      (∀ i, M₁.E.project _ (Rvec i) = mult • marks i) ∧
      (∀ {F : Type} [Field F] [Algebra K F] (τ : F →ₐ[K] ℂ)
        (Y : I → M₁.E.ambientPoints F),
        (∀ i, M₁.E.project _ (Y i) = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i)) →
        (∀ i, rankArchTorusSectionBeta M₁.E M₁.e M₁.s M₁.c M₁.k (Y i) = algebraMap K F (b i)) →
        ∀ i, mult • Y i = restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)) ∧
    ∃ Csample : ℝ, 0 ≤ Csample ∧ ∀ᶠ stage in atTop,
    let m := seq stage
    let g₂ := algebraMap ℚ K ((D₀.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((D₀.c₆ : ℚ)/216)
    ∀ (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (x : MarkParam I (PairIndex I) → ℚ_[p]) (z₀ : I → ℚ) (t : I → K)
    (z tC : I → ℂ) (γ₀ : PairIndex I → ℂ)
    (chart : EllipticChart (Labels WindowLabels)) (imag : K) (Y : ∀ i, Labels WindowLabels i → K),
    rankStopSectionRowJoinSpec (d:=d) L g₂ g₃ M₁ Rvec marks T₀ pr₀ κ₀ s₀ x₀ data betti p b₁ m r Csample mult Wbase W₁ T₁ x z₀ t z tC γ₀ chart imag Y := by
  obtain ⟨Rvec,proj,matchY,Csample,hC,window⟩ := rankStopSectionWindowGround (d:=d)
    L D₀ hD M₁ deg marks mult b ind T₀ pr₀ κ₀ s₀ hs₀ x₀ data betti hΛ aff p family₁ b₁ hb₁ scale hr
  refine ⟨Rvec,proj,matchY,Csample,hC,?_⟩
  filter_upwards [window] with stage win
  intro m g₂ g₃
  exact rankStopSectionRowJoin (d:=d) L g₂ g₃ M₁ Rvec marks T₀ pr₀ κ₀ s₀ x₀ data betti p b₁ m r Csample
    win hΛ mult
#print axioms rankStopSectionRowGround
end Q484.JointCrystal


