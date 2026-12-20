import Q484.HeightFull.ActualBostCubicAnalytic
import Q484.HeightFull.N6SpreadActualClassical
import Q484.HeightFull.RankStopSectionCoordGeo
import Q484.HeightFull.PicMilneUniversal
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
local instance actualBostPicBridgeLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualBostPicBridgeDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] Q484.JointCrystal.WindowTorus.group
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective
local notation "ShortX" => (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
local notation "ShortEmb" => (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

def ActualBostOriginAtlas : Prop :=
  ∀ [GrpObj ShortX] [IsCommMonObj ShortX] [Smooth (ShortX).hom] [GeometricallyConnected (ShortX).hom],
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
    letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) →
    ActualBostCubicAtlas (A:=A) e (markedShort g₂ g₃).a₆ (AlgebraicClosure K)

set_option backward.isDefEq.respectTransparency false in
theorem actualBostPicSelected (plane : PicMilnePlane g₂ g₃) (atlas : ActualBostOriginAtlas g₂ g₃)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinClassification jin ∧ ActionArchLaw g₂ g₃ jin := by
  obtain ⟨jin,origin,formula⟩ := plane
  refine ⟨jin, ?_, ?_⟩
  · obtain ⟨g,c,s,h,i,ih,ii,hi⟩ := actionCubicJin jin
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
    letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
    have org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
      unfold ActionJinOrigin at origin
      rw [← hi, ← Category.assoc] at origin
      have eq : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X).left ≫ i.hom.left =
          (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left :=
        congrArg (fun f : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX => f.left)
          (show (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.hom = 1 by rw [MonObj.one_comp])
      rw [eq] at origin
      exact origin
    obtain ⟨E,hu,hd⟩ := actualBostCubicAnalytic (A:=A) e (AlgebraicClosure K) g₂ g₃ lattice uniform sigma
      (vectorCubicClosed _ _).2.1 (vectorCubicClosed _ _).2.2.1 (@atlas g c s h org)
    intro B iso h₁ h₂
    letI : IsMonHom (i.symm ≪≫ iso).hom := show IsMonHom (i.inv ≫ iso.hom) by infer_instance
    letI : IsMonHom (i.symm ≪≫ iso).inv := show IsMonHom (iso.inv ≫ i.hom) by infer_instance
    obtain ⟨F,hF,hdeg⟩ := actualBostTransfer (B:=B) E hu hd (i.symm ≪≫ iso)
    exact picIdealBostUniversal F hF hdeg
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  change ActionArchJinLaw jin WC
  intro x y P Q R hp hq hr
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P Q R (formula σ x.toMul y.toMul P Q R hp hq hr)

end
include I in
theorem actualBostPicBridge (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp] :
    let g₂ := algebraMap ℚ L ((D₀.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ L ((D₀.c₆ : ℚ)/216)
    let ellShort : (markedShort g₂ g₃).IsElliptic := rankShortField D₀ hD L
    let d := Fintype.card (Col I (PairIndex I))
    ∀ (_ : PicMilnePlane g₂ g₃) (_ : ActualBostOriginAtlas g₂ g₃) (_ : entry75LatticeExistence)
      (_ : entry75ShortUniformization) (_ : ActionArchSigma),
    (∀ σ : L →+* ℂ, ∃ P, SignedPointPeriod ((D₀.map (Int.castRingHom L)).map σ) P) ∧
    ∃ (_ : GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)) (_ : IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆))
    (_ : Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom) (_ : GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom),
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    let closed : IsClosedImmersion e := (actionArchCommon g₂ g₃).1
    rankStopUniformResultN6 (A:=A) (I:=I) e g₂ g₃ prime Cp d := by
  intro g₂ g₃ ellShort d plane bost lattice unif sigma
  obtain ⟨jin,fm,law⟩ := actualBostPicSelected g₂ g₃ plane bost lattice unif sigma
  refine ⟨?_,rankStopActualClassicalN6 (I := I) (L := L) D₀ hD prime Cp jin fm law lattice unif sigma⟩
  obtain ⟨g,comm,smooth,connected,cl,iso,hi,hi',hp⟩ := actionJinExists jin fm
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆
  have arch := actionArchInput g₂ g₃ jin law lattice unif sigma iso hi hi' hp
  exact rankStopSectionCoordPeriod D₀ hD (A:=A) e arch


#print axioms actualBostPicSelected
#print axioms actualBostPicBridge
end Q484.HeightFull
