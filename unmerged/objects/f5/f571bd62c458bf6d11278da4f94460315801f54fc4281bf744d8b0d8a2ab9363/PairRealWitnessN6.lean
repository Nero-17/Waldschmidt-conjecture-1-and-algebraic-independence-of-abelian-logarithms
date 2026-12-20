import Q484.Crystal.PairRealInputN6
import Q484.JointCrystal.PairGuardStreamN6
open scoped NumberField
import Q484.HeightFull.TwistValue
import Q484.Crystal.PairJointPrimeN6
open Q484.Readout
open Filter Q484.Division
open Q484.CrystalFull Q484.Crystal Q484.Height
attribute [local instance] weierstrassAction
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open Q484.Geometry WeierstrassCurve.Affine Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000


theorem pairRealWitnessN6 {S : Type} [Fintype S] [DecidableEq S]
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω] [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : L →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hX : ∀ i, (E i).X = FW.wp (R i.1).periods)
    (hbase : ∀ i : Option S × Fin 2, algebraMap Ω ℂ (algebraMap L Ω (g₂ i.1)) = (E i).g₂)

    (hS : ∀ i, (E i).S = (R i.1).S)
    (hXC : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange Ω).baseChange ℂ))
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((markedShort (g₂ i) (g₃ i)).baseChange Ω))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
    (hcD : ∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow L Ω ℂ) a) =
      complexPointEmbedding (markedShort (g₂ i) (g₃ i)) Ω (b i a))
    (hb : ∀ i (g : Ω ≃ₐ[L] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (orient : ∀ i, (R i).Λ (1,0) * (R i).quasi (0,1) - (R i).Λ (0,1) * (R i).quasi (1,0) = 2 * Real.pi * Complex.I) 
    {K Base : Type} [Field K] [CharZero K] [Field Base] [NumberField Base]
    {p : ℕ} [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (X : S → Frame K)
    (imag : ∃ i : L, i ^ 2 = -1)
    (fw : ∀ F : IntermediateField L Ω, ∀ [NumberField F], Q484.Local.complexBallApproximation F)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (guard : let P := fun i => twistPeriods (R i).Λ (R i).quasi
             ∀ hf : (P none).adjugate.det ≠ 0,
               PairGuardStreamN6 L p place X (P none).adjugate (fun i => (P (some i)).adjugate) hf) :
    ∃ (A : Frame ℂ) (U : S → Frame ℂ),
      (∃ hf : A.det ≠ 0, PairGuardStreamN6 L p place X A U hf ∧
        PairClassicalN6 A U (fun i => markedShort (g₂ i) (g₃ i)) betti) ∧
      (∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic) ∧
      (∃ i : L, i ^ 2 = -1) ∧
      (∀ F : IntermediateField L Ω, ∀ [NumberField F], Q484.Local.complexBallApproximation F) ∧
      (∀ᶠ l in cofinite, GoodPlace betti l) ∧ (∀ r, A.det = (U r).det) := by
  obtain ⟨hf,he,data⟩ := pairRealInputN6 M g₂ g₃ deg family R betti hper E hzeta
    hX hbase hS hXC hY uD b ha hexp hcD hb compat orient
  exact ⟨_,_,⟨hf,guard hf,data⟩,fun i => inferInstance,imag,fw,hg,he⟩

#print axioms pairRealWitnessN6
end Q484.JointCrystal
