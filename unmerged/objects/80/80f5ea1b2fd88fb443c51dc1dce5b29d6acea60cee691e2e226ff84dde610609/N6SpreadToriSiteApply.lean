import Q484.HeightFull.RankStopPreparedSite
import Q484.HeightFull.N6SpreadToriSite
import Q484.HeightFull.N6SpreadToriReduced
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
local instance actualN6SpreadToriSiteApplyLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualN6SpreadToriSiteApplyDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
variable (D₀ : WeierstrassCurve.Affine ℤ)
local notation "modelTwo" => (algebraMap ℚ L ((D₀.c₄ : ℚ)/12))
local notation "modelThree" => (algebraMap ℚ L ((D₀.c₆ : ℚ)/216))
theorem rankStopToriSite_of_reducedN6 {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total) (c : L)
    [(markedShort modelTwo modelThree).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort modelTwo modelThree).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort modelTwo modelThree).Point)
    (data : MarkedArchClassical E e t c modelTwo) (injΛ : Function.Injective data.Λ)
    [(((markedShort modelTwo modelThree).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort modelTwo modelThree).baseChange L).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ modelTwo) (algebraMap L ℂ modelThree)).Point)
    (lg : (markedShort modelTwo modelThree).Point → ℂ)
    (d order : ℕ) [GrpObj (Q484.Mixed.schemeTorus L Unit)]
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (D : IntermediateField L K) [FiniteDimensional L D]
    (run : rankStopToriReducedN6 E e t c modelTwo modelThree prime Cp φ₀ sur points data injΛ u proj lg d order τK D) :
    rankStopToriSiteN6 D₀ E e t c prime Cp φ₀ sur points data injΛ u proj lg d order τK D := by
  unfold rankStopToriReducedN6 at run
  unfold rankStopToriSiteN6
  intro P
  refine Exists.imp (fun torus a1 => ?_) run
  refine Exists.imp (fun grp a2 => ?_) a1
  refine Exists.imp (fun comm a3 => ?_) a2
  refine Exists.imp (fun torBase a4 => ?_) a3
  refine Exists.imp (fun mon a5 => ?_) a4
  refine Exists.imp (fun polarData a6 => ?_) a5
  refine Exists.imp (fun G₀ a7 => ?_) a6
  refine Exists.imp (fun grp₀ a8 => ?_) a7
  refine Exists.imp (fun comm₀ a9 => ?_) a8
  refine Exists.imp (fun u₀ a10 => ?_) a9
  refine Exists.imp (fun v₀ a11 => ?_) a10
  refine Exists.imp (fun sq a12 => ?_) a11
  refine Exists.imp (fun hu a13 => ?_) a12
  refine Exists.imp (fun hv a14 => ?_) a13
  refine Exists.imp (fun fin a15 => ?_) a14
  refine Exists.imp (fun models₀ pair => ?_) a15
  refine And.imp_right (fun start => ?_) pair
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  refine Exists.imp (fun witness1 h0 => ?_) start
  refine And.imp_right (fun h1 => ?_) h0
  refine Exists.imp (fun witness2 h2 => ?_) h1
  refine Exists.imp (fun witness3 h3 => ?_) h2
  refine And.imp_right (fun h4 => ?_) h3
  refine And.imp_right (fun h5 => ?_) h4
  refine And.imp_right (fun h6 => ?_) h5
  refine And.imp_right (fun h7 => ?_) h6
  refine Exists.imp (fun witness4 h8 => ?_) h7
  refine Exists.imp (fun witness5 h9 => ?_) h8
  refine Exists.imp (fun witness6 h10 => ?_) h9
  refine Exists.imp (fun witness7 h11 => ?_) h10
  refine Exists.imp (fun witness8 h12 => ?_) h11
  refine And.imp_right (fun h13 => ?_) h12
  refine Exists.imp (fun witness9 h14 => ?_) h13
  refine Exists.imp (fun witness10 h15 => ?_) h14
  refine And.imp_right (fun h16 => ?_) h15
  refine And.imp_right (fun h17 => ?_) h16
  refine And.imp_right (fun h18 => ?_) h17
  refine And.imp_right (fun h19 => ?_) h18
  refine And.imp_right (fun h20 => ?_) h19
  refine And.imp_right (fun h21 => ?_) h20
  refine And.imp_right (fun h22 => ?_) h21
  refine And.imp_right (fun h23 => ?_) h22
  refine And.imp_right (fun h24 => ?_) h23
  refine And.imp_right (fun h25 => ?_) h24
  refine And.imp_right (fun h26 => ?_) h25
  refine And.imp_right (fun h27 => ?_) h26
  refine And.imp_right (fun h28 => ?_) h27
  refine And.imp_right (fun h29 => ?_) h28
  refine And.imp_right (fun h30 => ?_) h29
  refine And.imp_right (fun h31 => ?_) h30
  refine And.imp_right (fun h32 => ?_) h31
  refine And.imp_right (fun h33 => ?_) h32
  intro incl spread multiply fw targets targetsData
    ext flux seed roots embK localMap S Δ Θ tq hΘ small normUnit hPlace
  have result := h33 spread multiply fw targets targetsData
    ext flux seed roots embK localMap S Δ Θ tq hΘ small normUnit hPlace
  refine Exists.imp (fun b h34 => ?_) result
  refine Exists.imp (fun hb h35 => ?_) h34
  refine And.imp_right (fun h36 => ?_) h35
  refine Exists.imp (fun coord h37 => ?_) h36
  refine And.imp_right (fun h38 => ?_) h37
  refine And.imp_right (fun h39 => ?_) h38
  intro mult hm a poly choice x axisId degE hc hs hζ hΩmat hI hr b₀ A₀ α₁ ha₁' hA
    p₁ ucost hu₀ a₂ ha₁ hp chart coeff hne read hb₀' ha₀' hα z₀
    hD input heEmb image rep one hf hsmall hn hx wp dlmf compact hS hX hY hz free hq coeff₀ affineModel t₀ imag hbig run₀
  apply h39 mult hm a poly choice x
  let inc := (complexPointEmbedding (markedShort modelTwo modelThree) K).comp
    (weierstrassBasePoint (markedShort modelTwo modelThree) K)
  have inj : Function.Injective inc := by
    apply (complexPointEmbedding_injective (markedShort modelTwo modelThree) K).comp
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro a heq
    cases a with
    | zero => rfl
    | some x y h => cases heq
  refine rankStopPreparedSite D₀ data (markedShort modelTwo modelThree) _ witness9 injΛ witness10 G₀
    torBase u₀ v₀ sq witness1 points incl _ _ _ order b D embK localMap
    (fun j => ((S j : ℚ) : ℚ_[prime])) (fun j => ((Δ j : ℚ) : ℚ_[prime])) Θ tq coord
    hb mult hm a poly choice x τK axisId degE hc hs hζ hΩmat fw hI
    hr b₀ A₀ α₁ ha₁' hA p₁ ucost hu₀ a₂ ha₁ hp chart coeff hne read hb₀' ha₀' hα z₀
    hD input heEmb image u rep one hf targets targetsData ext flux seed hsmall hn hx
    wp dlmf compact hS hX hY hz points free inc inj ?_ coeff₀ affineModel t₀ imag hbig run₀
  intro i j
  rw [hq,← h21.left]
  exact h20.left _
#print axioms rankStopToriSite_of_reducedN6
end Q484.HeightFull

