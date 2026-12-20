import Q484.HeightFull.RankStopWaveFieldCast
import Q484.HeightFull.MarkedOrbitIdentify
import Q484.HeightFull.MarkedArchUniRealize
import Q484.HeightFull.RankStopWaveReady
import Q484.HeightFull.RankStopSectionGeneratedMarks
import Q484.HeightFull.RankStopSectionGeneratedCenter
import Q484.HeightFull.RankStopSectionRowGround
import Q484.HeightFull.RankArchChosenGalois
import Q484.HeightComplex.RankArchAffGiven
import Q484.SingleCrystal.WindowTorusLaw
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
local instance actualGenReadyLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualGenReadyDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance torGenReadyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
local instance actualGenReadyIndexFinite : ∀ i, Fintype ((Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) i) :=
  fun i => modeLabelsFintype ((psiAxisEquiv I).symm i)
open Q484.JointCrystal
set_option pp.maxSteps 180
theorem rankStopSectionGeneratedSite
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (embK : K →+* Cp) :
    RankStopWaveReady W p hW P Cp τK embK := by
  letI : (SW).IsElliptic := rankShortField W hW L
  letI := markedArchElliptic g₂W g₃W
  intro A e closed heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact f R₀ short W₁ T₁ log hw hflow hcont same inv
    m hm deep hsP zs zn chi ind nz rat nx ny pts par den σ tm S Δ hS hD hs0 hθ htq hunit hcast
    hx Ω x inst₀ poly hp hz a ha r hr ha₁ coeff Φ hread points marks
    torus grp comm torBase mon polarData G₀ grp₀ comm₀ u₀ v₀ sq hu hv fin models hmodels
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  intro identify hident moveL proj₀ move uni φ mark pc logF DF ulog hDF logeq hzero
    κ sF hsF hi hμ hsec qMark ψ exp embL logL z rMark mdel embed baseC value bad
    hexp expexact periods slope ptsExp zerosExp span lift lgLift baseSur emble val0 valnz
    valmov ax diff valmul finite badopen badsec incl b hb bEq coord hc₀ hc₁ z₀ chart t₀ imag himag extra
  unfold rankStopSectionLayerReady
  intro logp hlog hmul he rad hrad hu' Rstar projStar ext zC sC row col V tC gamma ht hg
  intro place ix Wbase betti seq Δ' scale W' T' hw' hf'
  letI : place.IsMaximal := (rankStopActualPlace p.val (embK.comp (algebraMap L K))).1
  letI : place.LiesOver (Ideal.span {(p.val : ℤ)}) := (rankStopActualPlace p.val (embK.comp (algebraMap L K))).2.1
  letI := (rankStopActualPlace p.val (embK.comp (algebraMap L K))).2.2
  have hcompat := rankArchAffGiven (A:=A) (F:=K) e g₂W g₃W φ₀ inj compat identify hident
  obtain ⟨hmarks,hind,hbase⟩ := rankStopSectionGeneratedMarks (Ab:=A) (SW) u₀ identify φ₀ inj sur hcompat
    points ind Rstar projStar 2 le_rfl
  have law₀ : ∀ a, moveL (u (data.projC (lg a))) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a := by
    intro a
    exact (congrArg (fun g : ℂ →+ (markedShort (algebraMap L ℂ g₂W) (algebraMap L ℂ g₃W)).Point =>
      g (lg a)) projEq.symm).trans (law a)
  let i₀ : I := Classical.arbitrary I
  have infinite : addOrderOf (points i₀) = 0 := by
    simpa only [one_smul] using markedIndependentOrder ind i₀ 1 one_ne_zero
  obtain ⟨κ₀,s₀,hs₀,tower⟩ := rankStopSectionGeneratedCenter E e heEmb t (c k) g₂W data g₃W u rep extn
    φ₀ marks inj compat sur (points i₀) infinite torus torBase lg realize law₀ (WindowTorus.law L)
    models u₀ v₀ sq Rstar ind (fun i j => Function.surjInv_eq sur _) hbase 2 le_rfl K DF φ κ sF hsF
    hi hμ hsec logF span hzero hDF logeq zC tC gamma (fun i => lgLift (points i)) hg
  let M : ManyNodeVectorModel L := ⟨A,E,e,inferInstance,heEmb,t,hs,k,c k,hc,_,model⟩
  letI : Algebra L Cp := (embK.comp (algebraMap L K)).toAlgebra
  let lifts := fun i (j : upperMarks i) => markedGroundMap (v₀ ≫ Pi.π torus (labelPair i j)) (2 • Rstar)
  obtain ⟨fam⟩ := family
  obtain ⟨Rvec,hproject,matchY,Csample,hC,windows⟩ := rankStopSectionRowGround
    (d:=Fintype.card (Col I (PairIndex I))) Cp W hW M deg (fun i => Function.surjInv sur (points i))
    2 (fun i => -(1 / (par (pts i) : L))) hind _ (fun i j => markedGroundMap (torBase (labelPair i j)))
    κ₀ s₀ hs₀ lifts data betti rfl ptsExp p.val (fun θ => fam θ.toRingHom) identify
    (rankArchChosenGalois e (SW) identify hident) scale hr
  refine ⟨Csample,hC,?_⟩
  filter_upwards [windows] with index window
  intro N nzN copN hcop F finF normal base liftT Q hQ β basis root hroot matchB coords
  letI : NumberField F := towerNumberField L F
  letI : Algebra F ℂ := (τK.comp F.val).toRingHom.toAlgebra
  letI : IsScalarTower L F ℂ := IsScalarTower.of_algebraMap_eq
    (fun a => ((τK.comp F.val).commutes a).symm)
  letI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨φ₁,compat₁⟩ := markedOrbitIdentify (A:=A) (F:=F) e g₂W g₃W heEmb image u rep
  have cast₁ := rankStopWaveFieldCast e (SW) identify hident φ₁ compat₁
  obtain ⟨log₁,D₁,law₁,realize₁⟩ :=
    markedArchUniRealize g₂W g₃W data.disc proj affine zeros data.h exactness data.ode sj F
  rw [projEq] at law₁
  obtain ⟨κ₁,s₁,hs₁,hi₁,hμ₁,tx,tp,tk,ts,init₁⟩ :=
    tower (F:=F) D₁ φ₁.toAddMonoidHom φ₁.injective compat₁ log₁ law₁ realize₁
  obtain ⟨hproj,hbase₁,htor₁⟩ := coords κ₁ hi₁
#print axioms rankStopSectionGeneratedSite
end Q484.HeightFull

