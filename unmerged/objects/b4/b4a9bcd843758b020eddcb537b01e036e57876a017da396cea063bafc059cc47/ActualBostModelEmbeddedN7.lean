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
local instance actualBostModelEmbeddedN7LabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualBostModelEmbeddedN7Decidable {B : Type} [Field B] [Algebra L B]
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

set_option backward.isDefEq.respectTransparency false in
theorem actualBostModelEmbeddedN7 (plane : PicMilnePlane g₂ g₃) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinOrigin jin ∧
      (∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
      ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
        ∀ P Q R : ellipticTriple WC,
          Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
          Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
          Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
          vectorCubicCases (WC).a₄ P.val Q.val R.val) ∧
      ∃ (A : AbelianVariety K) (i : jin.X ≅ A.variety) (e : A.variety.left ⟶ space (Fin 3) K),
        IsMonHom i.hom ∧ IsMonHom i.inv ∧ IsClosedImmersion e ∧
        i.hom.left ≫ e = jin.i ∧
        Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
        e ≫ projection (Fin 3) K = A.variety.hom ∧
        ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
  obtain ⟨jin,origin,formula⟩ := plane
  obtain ⟨g,c,s,h,i,ih,ii,hi⟩ := actionCubicJin jin
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
  have org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
    unfold ActionJinOrigin at origin
    rw [← hi, ← Category.assoc] at origin
    have eq : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X).left ≫ i.hom.left =
        (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left :=
      congrArg (fun f : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX => f.left)
        (show (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.hom = 1 by rw [MonObj.one_comp])
    rw [eq] at origin
    exact origin
  exact ⟨jin,origin,formula,A,i,e,ih,ii,(vectorCubicClosed _ _).1,hi,
    (vectorCubicClosed _ _).2.2.1,(vectorCubicClosed _ _).2.1,org⟩

#print axioms actualBostModelEmbeddedN7
end
end Q484.HeightFull
