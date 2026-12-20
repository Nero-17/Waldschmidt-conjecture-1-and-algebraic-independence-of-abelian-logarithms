import Q484.HeightFull.N7N6SpreadWaveAligned
import Q484.HeightFull.N7N6SpreadWaveFinishTorRun
import Q484.HeightFull.N6SpreadToriModelApply
import Q484.HeightFull.N6SpreadToriSiteApply
import Q484.HeightFull.MarkedOrbitLocalAligned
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

open Q484.HeightDisk Q484.Signed Q484.Stopping Q484.HeightGrid.Direct MvPolynomial
open Q484.HeightFull.MarkedArchClassical
variable [Algebra L ℂ]
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local instance n7n6SpreadtorAlignedApplyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem n7RankStopWaveAlignedApplyN6 (addition : rankAdditionSource)
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (run : N7RankStopWaveAlignedN6 W p hW P Cp τK D) :
    N7RankStopWaveFinishTorRunN6 W p hW P Cp τK D := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
  letI compactP := rankStandardTopologyCompact W p hW
  letI sep := rankStandardTopology W p rfl
  letI : (Wp).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hW
  letI : (SW).IsElliptic := rankShortField W hW L
  letI := markedArchElliptic g₂W g₃W
  intro A e closed heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact f R₀ short
  obtain ⟨W₁,T₁,hw,hflow,threshold,hpos,log,hcont,same,_,deep,inv,aligned⟩ :=
    markedOrbitLocalAligned p.val W d q eq
  refine ⟨threshold,hpos,?_⟩
  intro m hm hd zs zn chi ind nz rat nx ny pts par den σ tm S Δ hS hD hs0 hθ htq hunit hcast
    hx Ω x inst₀ poly hp hz a ha r hr ha₁ coeff Φ hread reduced
  have stage := rankStopToriSite_of_reducedN6 W E e t (c k) p.val Cp φ₀ sur
    (fun i => rankFrameImage W hW L (m • P i)) data injΛ u proj lg
    (Fintype.card (Col I (PairIndex I))) r τK D reduced
  have finalModel := rankStopToriModel_of_siteN6 W E e t (c k) p.val Cp φ₀ sur hW P m
    data injΛ u proj lg (Fintype.card (Col I (PairIndex I))) r τK D stage
  exact run (A:=A) e heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact W₁ T₁ log hw hflow hcont same inv
    m hm (deep m hd) (aligned P free m hm hd).1 zs zn chi ind nz rat nx ny S Δ hS hD hs0 hθ htq hunit
    hcast hx poly hp hz a ha r hr ha₁ coeff hread finalModel
#print axioms n7RankStopWaveAlignedApplyN6
end Q484.HeightFull



