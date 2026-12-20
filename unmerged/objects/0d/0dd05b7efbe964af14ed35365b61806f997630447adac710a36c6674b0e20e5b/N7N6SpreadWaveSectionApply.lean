import Q484.HeightFull.N7RankStopWaveSection
import Q484.HeightFull.RankStopWaveSectionApply
import Q484.HeightFull.N7N6SpreadWaveAligned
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
local instance n7actualSectionApplyLabFiniteN6 : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) n7actualSectionApplyDecidableN6 {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance n7torSectionApplyPrimeN6 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem n7RankStopWaveSectionApplyN6
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (embK : K →+* Cp)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (hI : ∃ y : L, y^2 = -1)
    (spread : ActionRankSpread L) (multiply : ActionRankMilneMultiplication)
    (targets : Set ImageTarget) (targetsData : ∀ target ∈ targets, ProbeTargetData target)
    (ext : ∀ target ∈ targets, target.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (roots : ∀ x : K, x ^ twistOrder p.val = 1 → ∃ y : L, algebraMap L K y = x)
    (hPlace : markedPlace (embK.comp (algebraMap L K)) ≠ ⊥)
    (run : N7RankStopWaveSection W p hW P Cp τK D embK fw hI) :
    N7RankStopWaveAlignedN6 W p hW P Cp τK D := by
  letI : (SW).IsElliptic := rankShortField W hW L
  letI := markedArchElliptic g₂W g₃W
  intro A e closed heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact f R₀ short W₁ T₁ log hw hflow hcont same inv
    m hm deep hsP zs zn chi ind nz rat nx ny pts par den σ tm S Δ hS hD hs0 hθ htq hunit hcast
    hx Ω x inst₀ poly hp hz a ha r hr ha₁ coeff Φ hread modelRun
  unfold rankStopToriModelN6 at modelRun
  refine Exists.elim modelRun (fun torus a1 => ?_)
  refine Exists.elim a1 (fun grp a2 => ?_)
  refine Exists.elim a2 (fun comm a3 => ?_)
  refine Exists.elim a3 (fun torBase a4 => ?_)
  refine Exists.elim a4 (fun mon a5 => ?_)
  refine Exists.elim a5 (fun polarData a6 => ?_)
  refine Exists.elim a6 (fun G₀ a7 => ?_)
  refine Exists.elim a7 (fun grp₀ a8 => ?_)
  refine Exists.elim a8 (fun comm₀ a9 => ?_)
  refine Exists.elim a9 (fun u₀ a10 => ?_)
  refine Exists.elim a10 (fun v₀ a11 => ?_)
  refine Exists.elim a11 (fun sq a12 => ?_)
  refine Exists.elim a12 (fun hu a13 => ?_)
  refine Exists.elim a13 (fun hv a14 => ?_)
  refine Exists.elim a14 (fun fin a15 => ?_)
  refine Exists.elim a15 (fun models₀ pair => ?_)
  have start := pair.right
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  refine Exists.elim start (fun witness1 h0 => ?_)
  have h1 := h0.right
  refine Exists.elim h1 (fun witness2 h2 => ?_)
  refine Exists.elim h2 (fun witness3 h3 => ?_)
  have h4 := h3.right
  have h5 := h4.right
  have h6 := h5.right
  have h7 := h6.right
  refine Exists.elim h7 (fun witness4 h8 => ?_)
  refine Exists.elim h8 (fun witness5 h9 => ?_)
  refine Exists.elim h9 (fun witness6 h10 => ?_)
  refine Exists.elim h10 (fun witness7 h11 => ?_)
  refine Exists.elim h11 (fun witness8 h12 => ?_)
  have h13 := h12.right
  refine Exists.elim h13 (fun witness9 h14 => ?_)
  refine Exists.elim h14 (fun witness10 h15 => ?_)
  have h16 := h15.right
  have h17 := h16.right
  have h18 := h17.right
  have h19 := h18.right
  have h20 := h19.right
  have h21 := h20.right
  have h22 := h21.right
  have h23 := h22.right
  have h24 := h23.right
  have h25 := h24.right
  have h26 := h25.right
  have h27 := h26.right
  have h28 := h27.right
  have h29 := h28.right
  have h30 := h29.right
  have h31 := h30.right
  have h32 := h31.right
  have h33 := h32.right
  have result := h33 spread multiply fw targets targetsData ext flux seed roots embK
    (algebraMap ℚ_[p.val] Cp) S Δ (orbitΘ pts q σ) (orbitTq pts q tm) hθ htq hunit hPlace
  refine Exists.elim result (fun b h34 => ?_)
  refine Exists.elim h34 (fun hb h35 => ?_)
  have h36 := h35.right
  refine Exists.elim h36 (fun coord h37 => ?_)
  have h38 := h37.right
  have h39 := h38.right
  refine h39 2 le_rfl 0 poly a x k deg hc hs hζ hΩmat hI hr coeff ha hread
    input heEmb image rep hz free hm law affine zeros nx ny ha₁ zs zn hx wp dlmf compact
    ind ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆] model ?_
  exact run (A:=A) e heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact W₁ T₁ log hw hflow hcont same inv
    m hm deep hsP zs zn chi ind nz rat nx ny S Δ hS hD hs0 hθ htq hunit hcast
    hx poly hp hz a ha r hr ha₁ coeff hread
    torus grp comm torBase mon polarData G₀ grp₀ comm₀ u₀ v₀ sq hu hv fin models₀ pair.left
    witness1 h0.left witness2 witness3 h3.left h4.left h5.left h6.left
    witness4 witness5 witness6 witness7 witness8 h12.left witness9 witness10
    h15.left h16.left h17.left h18.left h19.left h20.left h21.left h22.left h23.left
    h24.left h25.left h26.left h27.left h28.left h29.left h30.left h31.left h32.left
    b hb h35.left coord h37.left h38.left
#print axioms n7RankStopWaveSectionApplyN6
end Q484.HeightFull


