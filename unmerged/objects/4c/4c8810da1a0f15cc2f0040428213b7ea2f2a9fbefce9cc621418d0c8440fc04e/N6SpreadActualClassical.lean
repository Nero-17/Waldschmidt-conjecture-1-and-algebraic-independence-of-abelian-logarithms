import Q484.HeightFull.Rank61AllComplex
import Q484.HeightFull.N6SpreadActualUniform
import Q484.HeightFull.ActionArchInput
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
local instance n6SpreadActualClassicalLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) n6SpreadActualClassicalDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] Q484.JointCrystal.WindowTorus.group
open Q484.JointCrystal
include I in
theorem rankStopActualClassicalN6 (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp] :
    let g₂ := algebraMap ℚ L ((D₀.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ L ((D₀.c₆ : ℚ)/216)
    let ellShort : (markedShort g₂ g₃).IsElliptic := rankShortField D₀ hD L
    let d := Fintype.card (Col I (PairIndex I))
    ∀ (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) (_ : ActionJinClassification jin)
      (_ : ActionArchLaw g₂ g₃ jin) (_ : entry75LatticeExistence)
      (_ : entry75ShortUniformization) (_ : ActionArchSigma),
    ∃ (_ : GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)) (_ : IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆))
    (_ : Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom) (_ : GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom),
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    let closed : IsClosedImmersion e := (actionArchCommon g₂ g₃).1
    rankStopUniformResultN6 (A:=A) (I:=I) e g₂ g₃ prime Cp d := by
  intro g₂ g₃ ellShort d jin fm archLaw lattice unif sigma
  obtain ⟨g,comm,smooth,connected,cl,iso,hi,hi',hp⟩ := actionJinExists jin fm
  refine ⟨g,comm,smooth,connected,?_⟩
  intro A e closed
  have arch := actionArchInput g₂ g₃ jin archLaw lattice unif sigma iso hi hi' hp
  have he : e ≫ projection (Fin 3) L = A.variety.hom := (actionArchCommon g₂ g₃).2.1
  have image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  have produce := (actionArchCommon g₂ g₃).2.2
  have generated := produce cl arch
  unfold rankStopUniformResultN6
  refine Exists.imp (fun φ₀ mapData => ?_) generated
  have inj₀ := mapData.1
  have sur := mapData.2.1
  have compat₀ := mapData.2.2.1
  refine ⟨inj₀,sur,compat₀,?_⟩
  refine Exists.imp (fun E extData => ?_) mapData.2.2.2
  have degE := extData.2.1
  have hmodel := extData.2.2.1
  refine ⟨extData.1,degE,hmodel,?_⟩
  refine Exists.imp (fun t ht => ?_) extData.2.2.2
  refine Exists.imp (fun c hcoef => ?_) ht
  refine Exists.imp (fun k hk => ?_) hcoef
  have hs := hk.1
  have hc := hk.2.1
  obtain ⟨family,hall⟩ := rank61AllComplex (E:=E) (e:=e) (s:=t) he degE c k hc
    hk.2.2.1 g₂ g₃ image arch
  refine ⟨hs,hc,hk.2.2.1,⟨family⟩,?_⟩
  letI := markedArchElliptic g₂ g₃
  refine Exists.imp (fun data analytic => ?_) hk.2.2.2.2
  have injΛ := analytic.1
  refine ⟨injΛ,?_⟩
  refine Exists.imp (fun period hper => ?_) analytic.2
  have lat := hper.1
  have horient := hper.2.1
  have hX := hper.2.2.1
  have hζ := hper.2.2.2.1
  have projV := hper.2.2.2.2.1
  refine ⟨lat,horient,hX,hζ,projV,?_⟩
  refine Exists.imp (fun u hu => ?_) hper.2.2.2.2.2
  have rep := hu.1
  refine ⟨rep,?_⟩
  intro proj
  have affine := hu.2.1
  have zeros := hu.2.2.1
  refine ⟨affine,zeros,hu.2.2.2.1,hu.2.2.2.2.1,?_⟩
  refine Exists.imp (fun lg hlg => ?_) hu.2.2.2.2.2
  refine Exists.imp (fun extn hσ => ?_) hlg
  have law := hσ.1
  have realize := hσ.2
  refine ⟨law,realize,?_⟩
  intro points ind rational place _ _ order hr₀ pic nx₀ ny₀ dlmf compact hI K _ _ _ _ _ τK D _ uniform descent complement inverse lower
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
  have lines := actionPicLines (C:=A) e g₂ g₃ he image u rep pic
  have torusLaw := Q484.JointCrystal.WindowTorus.law L
  apply rankStopToriReduced_of_resultN6 E e t (c k) g₂ g₃ prime Cp φ₀ sur points data injΛ u proj lg d order τK D
    he ⟨_,rfl⟩ ⟨_,rfl⟩ rational image uniform descent complement inverse lower hd
  let M := WeierstrassCurve.map D₀ (Int.castRingHom L)
  obtain ⟨ell,_,i₁,i₂,i₃,i₄,i₆,eq₂,eq₃⟩ := rankStopActualIntegral D₀ hD L
  letI : M.IsElliptic := ell
  obtain ⟨h,hh,norm,hpair⟩ := chainOmegaHeightPair K (fun _ => M) (fun _ => g₂) (fun _ => g₃)
    (fun _ => eq₂) (fun _ => eq₃)
  obtain ⟨H,h₀,parallelogram,diff⟩ := hpair false
  let i := Classical.arbitrary I
  have horigin : addOrderOf (points i) = 0 := by
    simpa only [one_smul] using markedIndependentOrder ind i 1 one_ne_zero
  let idx := (Fintype.equivFin (Col I (PairIndex I))).symm
  exact rankStopActualToriN6 E e he t hs k (c k) hc _ hmodel g₂ g₃ prime Cp
    _ M i₁ i₂ i₃ i₄ i₆ eq₂ eq₃ h hh norm H parallelogram h₀ diff (algebraMap L K) rfl
    extn φ₀ inj₀ sur points ind data u rep period lat degE family proj rfl affine zeros lg law realize
    place d order hr₀ idx injΛ projV (points i) horigin compat₀ torusLaw lines
    nx₀ ny₀ hζ hX horient dlmf compact hI τK D (vectorCubicClosed _ _).2.2.1

#print axioms rankStopActualClassicalN6
end Q484.HeightFull


