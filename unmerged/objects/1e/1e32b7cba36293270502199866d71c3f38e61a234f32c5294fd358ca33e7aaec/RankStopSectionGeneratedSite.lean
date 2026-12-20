import Q484.HeightFull.RankArchGeneratedSiteFree
import Q484.HeightFull.RankArchGeneratedLattice
import Q484.HeightFull.RankArchGeneratedSigma
import Q484.HeightFull.MarkedOrbitLongX
import Q484.HeightComplex.RankArchGeneratedWaveChi
import Q484.HeightFull.RankStopSectionGeneratedLog
import Q484.HeightFull.RankStopSectionGeneratedCoeff
import Q484.HeightFull.RankStopSectionGeneratedChain
import Q484.HeightFull.MarkedArchChange
import Q484.HeightFull.RankStopSectionRowRun
import Q484.HeightFull.RankStopWaveFieldCast
import Q484.HeightFull.MarkedOrbitIdentify
import Q484.HeightFull.MarkedArchUniRealize
import Q484.HeightFull.RankStopWaveReady
import Q484.HeightFull.RankStopSectionGeneratedMarks
import Q484.HeightFull.RankStopSectionGeneratedCenterFull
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
open Q484.Height.SigmaPeriods
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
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
attribute [-instance] IntermediateField.instSMulSubtypeMem in
theorem rankStopSectionGeneratedSite
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (embK : K →+* Cp) :
    RankStopWaveReady W p hW P Cp τK embK := by
  run_tac do dbg_trace "LP_TACTIC 113"
  letI : (SW).IsElliptic := rankShortField W hW L
  run_tac do dbg_trace "LP_TACTIC 114"
  letI := markedArchElliptic g₂W g₃W
  run_tac do dbg_trace "LP_TACTIC 115"
  intro A e closed heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact f R₀ short W₁ T₁ log hw hflow hcont same inv
    m hm deep hsP zs zn chi ind nz rat nx ny pts par den σ tm S Δ hS hD hs0 hθ htq hunit hcast
    hx Ω x inst₀ poly hp hz a ha r hr ha₁ coeff Φ hread points marks
    torus grp comm torBase mon polarData G₀ grp₀ comm₀ u₀ v₀ sq hu hv fin models hmodels
  run_tac do dbg_trace "LP_TACTIC 121"
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  run_tac do dbg_trace "LP_TACTIC 122"
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  run_tac do dbg_trace "LP_TACTIC 123"
  intro identify hident moveL proj₀ move uni φ mark pc logF DF ulog hDF logeq hzero
    κ sF hsF hi hμ hsec qMark ψ exp embL logL z rMark mdel embed baseC value bad
    hexp expexact periods slope ptsExp zerosExp span lift lgLift baseSur emble val0 valnz
    valmov ax diff valmul finite badopen badsec incl b hb bEq coord hc₀ hc₁ z₀ chart t₀ imag himag extra
  unfold rankStopSectionLayerReady
  run_tac do dbg_trace "LP_TACTIC 128"
  intro logp hlog hmul he rad hrad hu' Rstar projStar ext zC sC row col V tC gamma ht hg
  run_tac do dbg_trace "LP_TACTIC 129"
  intro place ix Wbase betti seq Δ' scale W' T' hw' hf'
  run_tac do dbg_trace "LP_TACTIC 130"
  letI : place.IsMaximal := (rankStopActualPlace p.val (embK.comp (algebraMap L K))).1
  run_tac do dbg_trace "LP_TACTIC 131"
  letI : place.LiesOver (Ideal.span {(p.val : ℤ)}) := (rankStopActualPlace p.val (embK.comp (algebraMap L K))).2.1
  run_tac do dbg_trace "LP_TACTIC 132"
  letI := (rankStopActualPlace p.val (embK.comp (algebraMap L K))).2.2
  run_tac do dbg_trace "LP_TACTIC 133"
  have hcompat := rankArchAffGiven (A:=A) (F:=K) e g₂W g₃W φ₀ inj compat identify hident
  run_tac do dbg_trace "LP_TACTIC 134"
  obtain ⟨hmarks,hind,hbase⟩ := rankStopSectionGeneratedMarks (Ab:=A) (SW) u₀ identify φ₀ inj sur hcompat
    points ind Rstar projStar 2 le_rfl
  run_tac do dbg_trace "LP_TACTIC 136"
  have law₀ : ∀ a, moveL (u (data.projC (lg a))) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a := by
    intro a
    exact (congrArg (fun g : ℂ →+ (markedShort (algebraMap L ℂ g₂W) (algebraMap L ℂ g₃W)).Point =>
      g (lg a)) projEq.symm).trans (law a)
  let i₀ : I := Classical.arbitrary I
  run_tac do dbg_trace "LP_TACTIC 141"
  have infinite : addOrderOf (points i₀) = 0 := by
    simpa only [one_smul] using markedIndependentOrder ind i₀ 1 one_ne_zero
  run_tac do dbg_trace "LP_TACTIC 143"
  obtain ⟨κ₀,s₀,hs₀,tower⟩ := rankStopSectionGeneratedCenterFull E e heEmb t (c k) g₂W data g₃W u rep extn
    φ₀ marks inj compat sur (points i₀) infinite torus torBase lg realize law₀ (WindowTorus.law L)
    models u₀ v₀ sq Rstar ind (fun i j => Function.surjInv_eq sur _) hbase 2 le_rfl K DF φ κ sF hsF
    hi hμ hsec logF span hzero hDF logeq zC tC gamma (fun i => lgLift (points i)) hg
  let M : ManyNodeVectorModel L := ⟨A,E,e,inferInstance,heEmb,t,hs,k,c k,hc,_,model⟩
  run_tac do dbg_trace "LP_TACTIC 148"
  letI : Algebra L Cp := (embK.comp (algebraMap L K)).toAlgebra
  let lifts := fun i (j : upperMarks i) => markedGroundMap (v₀ ≫ Pi.π torus (labelPair i j)) (2 • Rstar)
  run_tac do dbg_trace "LP_TACTIC 150"
  obtain ⟨fam⟩ := family
  run_tac do dbg_trace "LP_TACTIC 151"
  obtain ⟨Rvec,hproject,matchY,Csample,hC,windows⟩ := rankStopSectionRowGround
    (d:=Fintype.card (Col I (PairIndex I))) Cp W hW M deg (fun i => Function.surjInv sur (points i))
    2 (fun i => -(1 / (par (pts i) : L))) hind _ (fun i j => markedGroundMap (torBase (labelPair i j)))
    κ₀ s₀ hs₀ lifts data betti rfl ptsExp p.val (fun θ => fam θ.toRingHom) identify
    (rankArchChosenGalois e (SW) identify hident) scale hr
  run_tac do dbg_trace "LP_TACTIC 156"
  refine ⟨Csample,hC,?_⟩
  filter_upwards [windows, scale.m_top.eventually (rankArchGeneratedSiteFree ix),
    scale.m_top.eventually (eventually_ge_atTop 3)] with index window perRun largeSite
  run_tac do dbg_trace "LP_TACTIC 159"
  intro N nzN copN hcop F finF normal base liftT Q hQ β basis root hroot matchB coords
  run_tac do dbg_trace "LP_TACTIC 160"
  letI : NumberField F := towerNumberField L F
  run_tac do dbg_trace "LP_TACTIC 161"
  letI : Algebra F ℂ := (τK.comp F.val).toRingHom.toAlgebra
  run_tac do dbg_trace "LP_TACTIC 162"
  letI : IsScalarTower L F ℂ := IsScalarTower.of_algebraMap_eq
    (fun a => ((τK.comp F.val).commutes a).symm)
  run_tac do dbg_trace "LP_TACTIC 164"
  letI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  run_tac do dbg_trace "LP_TACTIC 165"
  obtain ⟨φ₁,compat₁⟩ := markedOrbitIdentify (A:=A) (F:=F) e g₂W g₃W heEmb image u rep
  run_tac do dbg_trace "LP_TACTIC 166"
  have cast₁ := rankStopWaveFieldCast e (SW) identify hident φ₁ compat₁
  let ρ := u.trans (moveL.trans (markedTransport (markedComplexCurve (F:=F) g₂W g₃W)).symm)
  let vF := ρ.toAddMonoidHom.comp data.projC
  let log₁ := fun a => Function.invFun vF (complexPointEmbedding (SW) F a)
  run_tac do dbg_trace "LP_TACTIC 170"
  obtain ⟨law₁,⟨D₁,realize₁⟩,_⟩ := data.rankStopSectionGeneratedLog proj affine zeros u projEq F
  run_tac do dbg_trace "LP_TACTIC 171"
  have exactnessF (a : ℂ) : vF a = 0 ↔ ∃ v, data.Λ v = a := by
    change ρ (data.projC a) = 0 ↔ _
    rw [map_eq_zero_iff ρ ρ.injective,data.exactness]
  run_tac do dbg_trace "LP_TACTIC 174"
  obtain ⟨κ₁,s₁,hs₁,hi₁,hμ₁,tx,tp,tk,ts,charts,section_map,kernel_map,init₁⟩ :=
    tower (F:=F) D₁ φ₁.toAddMonoidHom φ₁.injective compat₁ log₁ law₁ realize₁
  run_tac do dbg_trace "LP_TACTIC 176"
  obtain ⟨hproj,hbase₁,htor₁⟩ := coords κ₁ hi₁
  run_tac do dbg_trace "LP_TACTIC 177"
  have hmarksF (i : I) : restrictPoints A.variety (fieldPointArrow L F)
      (Function.surjInv sur (points i)) = base i (restrictPoints G₀ (fieldPointArrow L F) Rstar) :=
    hmarks (F:=F) i
  run_tac do dbg_trace "LP_TACTIC 180"
  have freeF (i : I) (n : ℤ)
      (hn : n • base i (restrictPoints G₀ (fieldPointArrow L F) Rstar) = 0) : n = 0 := by
    rw [← hmarksF,← map_zsmul] at hn
    have h₀ := (fieldPoints_injective L F A.variety) (hn.trans (map_zero (restrictPoints A.variety (fieldPointArrow L F))).symm)
    have hi : φ₀ (Function.surjInv sur (points i)) = points i := Function.surjInv_eq sur _
    have hp := congrArg φ₀ h₀
    rw [map_zsmul,hi,map_zero] at hp
    by_contra hn₀
    have horder := markedIndependentOrder ind i n hn₀
    rw [hp,addOrderOf_zero] at horder
    exact one_ne_zero horder
  run_tac do dbg_trace "LP_TACTIC 191"
  have hπ (i : I) : restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ))
      (base i (restrictPoints G₀ (fieldPointArrow L F) Rstar)) = data.projC (zC i) := by
    rw [← hmarksF,markedArchIncl]
    have hi : φ₀ (Function.surjInv sur (points i)) = points i := Function.surjInv_eq sur _
    have hzC : zC i = lg (points i) := lgLift (points i)
    apply φ.injective
    have heq := logeq (Function.surjInv sur (points i))
    rw [hi] at heq
    rw [hzC,← heq,hzero]

  run_tac do dbg_trace "LP_TACTIC 201"
  have hbcoef (i : I) : algebraMap L ℂ (-(1 / (par (pts i) : L))) = tC i - data.ζ (zC i) :=
    rankStopSectionGeneratedCoeff W hW L proj affine zeros (m • P i) (nz i) (zC i)
      (by rw [show zC i = lg (points i) from lgLift (points i)]; exact law _) (tC i) (data.ζ (zC i)) (ht i)
  run_tac do dbg_trace "LP_TACTIC 204"
  have towerRat (Y : Type) [Field Y] [NumberField Y] [Algebra Y ℂ] : IsScalarTower ℚ Y ℂ :=
    IsScalarTower.of_algebraMap_eq (fun a => DFunLike.congr_fun
      (Subsingleton.elim (algebraMap ℚ ℂ) ((algebraMap Y ℂ).comp (algebraMap ℚ Y))) a)
  run_tac do dbg_trace "LP_TACTIC 207"
  letI := towerRat F
  run_tac do dbg_trace "LP_TACTIC 208"
  have hgal := rankArchChosenGalois e (SW) φ₁ compat₁
  run_tac do dbg_trace "LP_TACTIC 209"
  obtain ⟨c₁,Q₀,hQ₀,row₁,hcol,colT,hq,center,h₁,pr,bt,hR,hrv,mul,rowU,chain⟩ :=
    rankStopSectionGeneratedChain (F:=F) (N:=N) M ix data g₃W torBase u₀ v₀ Rstar zC tC gamma 2 hcop
      (fun i => Function.surjInv sur (points i)) Q hQ β basis root hroot κ₁ (coords κ₁ hi₁)
      freeF (fun i => -(1 / (par (pts i) : L))) φ₁.toAddMonoidHom φ₁.injective compat₁ deg
      hζ u proj projEq affine zeros lg law wp dlmf compact points ind nx ny imag himag betti rfl rfl
      identify matchB (fun i => (lgLift (points i)).symm) (hmarks (F:=F)) hπ hbcoef Rvec
      matchY cast₁ s₁ hs₁ section_map kernel_map hgal D₁
      realize₁ hμ₁ (by
        intro i j
        have ini := init₁ i j data.h exactnessF
        rw [show zC j.val = lg (points j.val) from lgLift _] at ini
        exact ini)
  let bF := fun i => restrictPoints A.variety (fieldPointArrow L F) (Function.surjInv sur (points i))
  run_tac do dbg_trace "LP_TACTIC 222"
  have rationalSite (i : I) : φ₁ (bF i) = weierstrassBasePoint (SW) F (points i) :=
    (rankArchAffGiven (A:=A) (F:=F) e g₂W g₃W φ₀ inj compat φ₁ compat₁ _).trans
      (congrArg (weierstrassBasePoint (SW) F) (Function.surjInv_eq sur (points i)))
  run_tac do dbg_trace "LP_TACTIC 225"
  have markedSite (i : I) : base i (restrictPoints G₀ (fieldPointArrow L F) Rstar) = bF i :=
    (hmarksF i).symm
  run_tac do dbg_trace "LP_TACTIC 227"
  obtain ⟨ch,hcastF,_,_,_,_,_,_,eqU⟩ :=
    M.rankStopSectionGeneratedChart data g₃W φ₁.toAddMonoidHom φ₁.injective compat₁ hζ u proj projEq
      affine zeros lg law wp dlmf compact points ind nx ny imag himag betti rfl rfl identify β matchB cast₁
  run_tac do dbg_trace "LP_TACTIC 230"
  have hpF (i : I) (j : upperMarks i) : vF (chart.q (.inl i) j) =
      complexPointEmbedding (SW) F (φ₁ (bF j.val)) := by
    change ρ (data.projC (lg (points j.val))) = _
    rw [← show zC j.val = lg (points j.val) from lgLift _, ← hπ j.val, markedSite]
    exact hcastF _
  run_tac do dbg_trace "LP_TACTIC 235"
  obtain ⟨_,_,_,_,hcX,_⟩ := rankArchGeneratedRecoverFree (K:=L) (F:=F) W hW P m ind φ₁ base
    (restrictPoints G₀ (fieldPointArrow L F) Rstar) bF rationalSite markedSite
  run_tac do dbg_trace "LP_TACTIC 237"
  have hzF (i : I) (j : upperMarks i) : (gridAffineX (SW) (φ₁ (bF j.val)))⁻¹ = algebraMap ℚ F (z₀ j.val) := by
    have eqX (a : ((SW).baseChange F).Point) : gridAffineX (SW) a = markedX a := by cases a <;> rfl
    rw [eqX, ← markedSite]
    exact (hcX j.val).symm
  run_tac do dbg_trace "LP_TACTIC 241"
  have expSite : 1 ≤ 2*r := by omega
  run_tac do dbg_trace "LP_TACTIC 242"
  have sizeSite : 4 < N*N := by
    have powSite : 3 ≤ N := largeSite.trans (le_self_pow₀ (by omega : 1 ≤ seq index) (by omega : 2*r ≠ 0))
    exact lt_of_lt_of_le (by decide : 4 < 3*3) (Nat.mul_le_mul powSite powSite)
  run_tac do dbg_trace "LP_TACTIC 245"
  obtain ⟨Λ,ex,zero,dz,hf₂,hf₃⟩ := letI : (SW).IsElliptic := rankShortField W hW L
  rankArchGeneratedLattice data g₃W wp hζ proj affine
  run_tac do dbg_trace "LP_TACTIC 247"
  have hLogSite := rankArchGeneratedLogLaw E e t (c k) g₂W g₃W data φ₁ compat₁ u rep log₁ law₁
  run_tac do dbg_trace "LP_TACTIC 248"
  letI : (Wp).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hW
  run_tac do dbg_trace "LP_TACTIC 252"
  obtain ⟨hχ,hqSite⟩ := Q484.Height.rankArchGeneratedWaveChi W p d W₁ T₁ hw hflow P m q log same deep chi nz
  run_tac do dbg_trace "LP_TACTIC 253"
  have hXSite := markedOrbitLongX W p.val d W₁ T₁ hw hflow
  run_tac do dbg_trace "LP_TACTIC 254"
  obtain ⟨σSite,hσSite,hplaceSite,baseSite⟩ := ext F
  run_tac do dbg_trace "LP_TACTIC 255"
  letI : (WeierstrassCurve.map W (Int.castRingHom F)).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hW
  run_tac do dbg_trace "LP_TACTIC 259"
  letI : ((SW).baseChange F).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (WeierstrassCurve.IsElliptic.isUnit (W:=SW)).map (algebraMap L F)
  run_tac do dbg_trace "LP_TACTIC 263"
  have per := perRun (K:=L) (F:=F) (L:=Cp) (J:=K) (2*r) expSite
    M W (rankArchLatticeModel data Λ ex) φ₀ inj compat φ₁ compat₁ (IsScalarTower.toAlgHom L F ℂ)
    deg hc hs log₁ hLogSite D₁ sur hW P free m hm torBase (fun j => v₀ ≫ Pi.π torus j)
    Rstar (fun j => models j.val.1 ⟨j.val.2,j.property⟩) (fun j => mapFieldPoints (L:=F) (torBase j))
    (fun j => κ₁ j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => s₁ j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => hs₁ j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => hμ₁ j.val.1 ⟨j.val.2,j.property⟩)
    Q₀ hQ₀ base (fun j => hproj j.val.1 ⟨j.val.2,j.property⟩) β c₁ root row₁ colT h₁ pr heEmb (SW).a₄ (SW).a₆ image realize₁
    Λ ex rfl zero dz hf₂ hf₃ p.val place rationalSite markedSite W₁ T₁ hw hflow
    q log same deep hsP bt R₀ l hl logp hlog hmul he Δ hD hθ hχ hqSite hx
    (NeZero.pos N) copN u rep sizeSite 2 W' T' hw' hf'
    S hS coord hc₀ (fun j => hi₁ j.val.1 ⟨j.val.2,j.property⟩) hc₁ (fun j => charts j.val.1 ⟨j.val.2,j.property⟩) ind hXSite htq rad hrad hu' σSite hplaceSite baseSite

  let U₁ := AddSubgroup.zmultiples Q₀ ⊔ killedBy N (schemePoints G₀ (Over.mk (fieldSpecMap L F)))
  run_tac do dbg_trace "LP_TACTIC 278"
  letI := rankStopSectionAction N Q₀ (fun g : F ≃ₐ[L] F => by rw [hQ₀]; exact smul_extendPoints g Rstar)
  let cQ : U₁ := ⟨Q₀,le_sup_left (a:=AddSubgroup.zmultiples Q₀) (b:=killedBy N _)
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ℤ Q₀⟩)⟩
  let cR := N • cQ
  let π' := fun i => (base i).comp U₁.subtype
  let tors := (rankStopSectionTorsion N Q₀).trans c₁
  let lift' := fun i j => (liftT i j).comp U₁.subtype
  let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (torBase (labelPair i j))
  let Y := Q484.Height.MarkedProjection.marks (fun (i : I) (j : upperMarks i) => markedY (points j.val))
  let tr := fun (i : I) (j : upperMarks i) => restrictPoints (torus (labelPair i j)) (fieldPointArrow L F)
  run_tac do dbg_trace "LP_TACTIC 288"
  have site : rankStopSectionRowRunSpec (K:=L) (D:=K) (I:=I) (d:=Fintype.card (Col I (PairIndex I))) Cp g₂W g₃W M Rvec
      (fun i => Function.surjInv sur (points i))
      (fun i j => schemePoints (torus (labelPair i j)) (Over.mk (𝟙 (Spec (.of L)))))
      (fun i j => markedGroundMap (torBase (labelPair i j)))
      κ₀ s₀ lifts data betti p.val identify (seq index) r Csample 2 Wbase W' T' x z₀ t₀
      (fun i => (2:ℕ) • zC i) (fun i => (2:ℕ) • tC i) ((2:ℕ) • gamma) chart imag Y :=
    rankStopSectionRowRun (K:=L) (D:=K) (I:=I) (d:=Fintype.card (Col I (PairIndex I))) Cp g₂W g₃W M Rvec
    (fun i => Function.surjInv sur (points i))
    (fun i j => schemePoints (torus (labelPair i j)) (Over.mk (𝟙 (Spec (.of L)))))
    (fun i j => markedGroundMap (torBase (labelPair i j)))
    κ₀ s₀ lifts data betti p.val identify (seq index) r Csample 2 Wbase W' T' x z₀ t₀
    (fun i => (2:ℕ) • zC i) (fun i => (2:ℕ) • tC i) ((2:ℕ) • gamma) chart imag Y
    (window Wbase W' T' x z₀ t₀ (fun i => (2:ℕ) • zC i) (fun i => (2:ℕ) • tC i)
      ((2:ℕ) • gamma) chart imag Y)
  unfold rankStopSectionRowRunSpec at site
  run_tac do dbg_trace "LP_TACTIC 303"
  exact site (F:=F) (Z:=↥U₁) ix copN place rfl ((2:ℕ) • cR) tors β π'
    φ₁.toAddMonoidHom φ₁.injective cast₁ (AddMonoidHom.pi h₁) hrv (fun z i => (pr i z).symm)
    compat₁ πT κ₁ s₁ hs₁ lift' (fun i j z => hproj i j z.val) tr (by
      intro i j
      change _ = liftT i j ((2:ℕ) • N • Q₀)
      rw [hQ₀]
      exact tx i j) tp tk ts
    ((2:ℕ) • cQ) (smul_comm _ _ _) root _ _ image matchB vF eqU rfl ⟨mul,rowU,chain⟩ hq hpF hzF per
#print axioms rankStopSectionGeneratedSite
end Q484.HeightFull

