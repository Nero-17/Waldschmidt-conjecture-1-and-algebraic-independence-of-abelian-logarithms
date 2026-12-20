import Q484.HeightFull.N7N6SpreadWaveSectionApply
import Q484.HeightFull.N7N6SpreadWaveAlignedApply
import Q484.HeightFull.N7RankStopWaveReady
import Q484.HeightFull.N7N6SpreadWaveFinishTorRun
import Q484.HeightFull.N6ExactWithHall
import Q484.HeightFull.N6OriginData
import Q484.HeightFull.N6SpreadWaveFinishTorPic
import Q484.HeightFull.N6SpreadActualBostPeriod
import Q484.HeightFull.N6SpreadWaveFinishTorUniform
import Q484.HeightFull.N6SpreadWaveFinishTorRaw
import Q484.HeightFull.N6SpreadWaveAlignedApply
import Q484.HeightFull.RankStopWaveSectionExact
import Q484.HeightFull.N6SpreadWaveSectionApply
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency true

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance n7HallBaseDirectionExactLabFiniteN6Origin : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
open Q484.Signed Q484.Stopping Q484.QuantTheta Q484.Perimeter IsLocalRing
open scoped CategoryTheory.Obj
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) n7HallBaseDirectionExactDecidableN6Origin {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance n7HallBaseDirectionExactPrimeN6Origin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

open Q484.Height.MarkedUnit Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData Q484.HeightComplex
open Q484.Curve Q484.Division
open scoped NumberField

open scoped TensorProduct
open Q484.Scales Q484.Mixed Topology
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option synthInstance.maxHeartbeats 350000

open Q484.MovingCompare
local notation "Wp" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p.val])
open MvPolynomial
local notation "Kbar" => AlgebraicClosure ℚ
theorem n7N6BaseWithHall
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (uniform : RankMilneRealUniformization) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (targets : Set ImageTarget) (targetsData : ∀ target ∈ targets, ProbeTargetData target)
    (ext : ∀ target ∈ targets, target.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (sources : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar] (τK : Kbar →ₐ[L] ℂ) (embK : Kbar →+* Cp)
      (hI : ∃ y : L, y^2 = -1)
      (_ : ∀ x : Kbar, x ^ twistOrder p.val = 1 → ∃ y : L, algebraMap L Kbar y = x)
      (_ : markedPlace (embK.comp (algebraMap L Kbar)) ≠ ⊥),
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      RankStopPicSource L g₂ g₃ ∧ ActionSubReferences L Kbar ∧
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankSpread L ∧
      N6OriginData g₂ g₃ ∧
      N7RankStopWaveReady W p hW P Cp τK embK) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      (∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
        (∀ᶠ u in 𝓝 0, L (e u) = u) ∧ q = L.comp (bernardiActualPoint W p.val)) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
        rank63ExactBatch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
          (rank63Frame W p.val R₀ l q P m) := by
  let embK : Kbar →+* Cp := (IsAlgClosed.lift : Kbar →ₐ[ℚ] Cp).toRingHom
  obtain ⟨L,nf,alg,gal,τK,hI,roots,hPlace,hmax,hover⟩ := actionRankFields p.val Cp embK
  obtain ⟨pic,descent,complement,inverse,lower,spread,curveData,
    run⟩ := sources L τK embK hI roots hPlace
  let D : IntermediateField L Kbar := ⊥
  letI : FiniteDimensional L D := by unfold D; infer_instance
  have aligned : N7RankStopWaveAlignedN6 W p hW P Cp τK D :=
    n7RankStopWaveSectionApplyN6 W p hW P Cp τK D embK fw hI spread
      multiply targets targetsData ext flux seed roots hPlace
      (n7rankStopWaveReadyApply W p hW P Cp τK D embK fw hI run)
  have full : N7RankStopWaveFinishTorRunN6 W p hW P Cp τK D :=
    n7RankStopWaveAlignedApplyN6 W p hW addition P Cp τK D aligned
  apply n6ExactWithHall W p hW addition localLog lattice P free Cp
    (markedPlace (embK.comp (algebraMap L Kbar))) pic hI τK D uniform descent complement
    inverse lower curveData unif
  refine fun {A} e closed heEmb image input R d q l h hq hl hn => ?_
  obtain ⟨U₀,hU,V,hV,endpoint⟩ :=
    n7RankStopWaveFinishTorSupplyN6 W p hW P Cp τK D free full (A:=A) e heEmb image input R d q l h hq hl hn
  refine ⟨U₀,hU,V,hV,?_⟩
  intro φ₀ inj sur compat E he deg model t c k hs hc read family _evidence
  exact endpoint φ₀ inj sur compat E he deg model t c k hs hc read ⟨family,_evidence.1⟩

#print axioms n7N6BaseWithHall
end Q484.HeightFull







