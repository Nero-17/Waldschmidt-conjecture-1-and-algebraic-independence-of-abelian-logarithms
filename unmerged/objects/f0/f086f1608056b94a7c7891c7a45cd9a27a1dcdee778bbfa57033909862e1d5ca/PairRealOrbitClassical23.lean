import Q484.JointCrystal.PairRealOrbitBasis23
import Q484.JointCrystal.PairRealClassicalPivot23
import Q484.JointCrystal.ManyPairRealClassical
import Q484.JointCrystal.PairRealPivotAction23
import Q484.JointCrystal.ManyPairRealField
import Q484.JointCrystal.ManyPairRealModels
import Q484.SingleCrystal.ChainRainerCompact
import Q484.SingleCrystal.ChainSelectDlmf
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Q484.Curve Q484.Main
theorem pairRealOrbitClassical23 {S : Type} [Fintype S] [DecidableEq S]
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [CharZero Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : L →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 0 r =
      (betti i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 1 r =
      (R i.1).quasi (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (betti i.1).Λ (R i.1).quasi)
    (period_eq : ∀ i k, (betti i.1).Λ k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hX : ∀ i, (E i).X = FW.wp (periods i))
    (hbase : ∀ i : Option S × Fin 2, algebraMap Ω ℂ (algebraMap L Ω (g₂ i.1)) = (E i).g₂)
    (fw : ∀ (F : IntermediateField L Ω) [NumberField F], complexBallApproximation F)
    (hS : ∀ i, (E i).S = (R i.1).S)
    (hXC : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange Ω).baseChange ℂ))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hz : ∀ i z, (R i).S z = 0 ↔ (betti i).exp z = 0)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
 [∀ i, ((((markedShort (g₂ i) (g₃ i)).baseChange L).baseChange ℂ).toAffine).IsElliptic]
    [∀ i, IsClosedImmersion (M i).e]
    (he : ∀ i, (M i).e ≫ projection (Fin 3) L = (M i).A.variety.hom)
    (image : ∀ i, Set.range (M i).e = ↑(vectorCubicSet (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆))
    (u : ∀ i, (M i).A.pointsOver ℂ ≃+ ((((markedShort (g₂ i) (g₃ i)).baseChange L).baseChange ℂ).toAffine).Point)
    (rep : ∀ i, ∀ y : (M i).A.pointsOver ℂ, ∃ P : ellipticTriple ((((markedShort (g₂ i) (g₃ i)).baseChange L).baseChange ℂ).toAffine),
      tripleToAffine ((((markedShort (g₂ i) (g₃ i)).baseChange L).baseChange ℂ).toAffine) P = u i y ∧
      ∃ (j : Fin 3) (hj : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ (M i).e) j),
        ∀ l, P.val l = P.val j * affineCoord (L := ℂ) (K := L) (I := Fin 3)
          (y.toMul.left ≫ (M i).e) j hj l) :
    ∃ b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((markedShort (g₂ i) (g₃ i)).baseChange Ω),
    (∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1]) ∧
    ((∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow L Ω ℂ) a) =
      complexPointEmbedding (markedShort (g₂ i) (g₃ i)) Ω (b i a)) →
    ManyPairRealField betti u₀ v₀) := by
  obtain ⟨b,compat⟩ := pairRealOrbitBasis23 (Ω:=Ω) M g₂ g₃ he image u rep
  refine ⟨b,compat,?_⟩
  intro hcD
  exact pairRealClassicalPivot23 u₀ v₀ hu hv M g₂ g₃ deg family R betti hper E periods hzeta hΛ hη
    sigma period_eq zeros hX hbase fw hS hXC hY uD b ha hz hexp hcD compat

#print axioms pairRealOrbitClassical23
end Q484.JointCrystal