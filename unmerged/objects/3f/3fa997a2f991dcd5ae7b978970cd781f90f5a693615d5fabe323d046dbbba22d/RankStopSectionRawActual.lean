import Q484.HeightFull.RankStopSectionRaw
import Q484.HeightFull.RankStopSectionPlane
import Q484.HeightFull.RankStopSectionLeft
import Q484.HeightFull.RankStopSectionGeo
import Q484.HeightFull.ChosenTowerGeoSupply
import Q484.HeightFull.RankStopSectionInputs
import Q484.HeightFull.ChosenTowerGeoInputs
import Q484.HeightFull.RankStopSectionTower
import Q484.HeightFull.ChosenTowerInputs
import Q484.HeightFull.RankStopActualPlace
import Q484.HeightFull.RankStopActualLeft
import Q484.HeightFull.RankStopSectionRoots
import Q484.HeightFull.RankStopActualWaveTower
import Q484.HeightFull.RankStopMassRootActual
import Q484.HeightFull.RankStopActualSection
import Q484.HeightFull.RankStopCoprime
import Q484.HeightFull.MarkedOrbitSectionPoint
import Q484.HeightFull.RankStopOutcomePicked
import Q484.HeightFull.RankStopWaveField
import Q484.HeightFull.RankStopPickedReadAt
import Q484.HeightFull.RankStopTwistZero
import Q484.HeightFull.RankStopReadyInput
import Q484.HeightFull.RankStopChosenValueLate
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

open Q484.CompareFull Q484.TraceComplex Q484.OnePlaceFull Q484.QuantTheta Q484.MovingCompare Q484.General Q484.Perimeter Q484.TraceNext Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.Tensor Q484.Spectral Q484.Smooth Q484.Corners Q484.Compression
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact

open Q484.CompareFull.Split Q484.HeightFull Q484.AddChange Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.HeightDisk Q484.Arch Q484.ReceivingFull Q484.PositiveSection Q484.ChartPhysical Q484.FourierCut Q484.Local Q484.NodeVary Q484.QuantTheta Q484.Signed.Direct Q484.HeightGrid.Direct
attribute [local instance] sectionAlgebra
set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 8192
variable {I : Type} [LinearOrder I] [Fintype I]
local instance sectionRawActualFin : ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.Perimeter Q484.Spectral Q484.Tensor
 theorem rankStopSectionRawActual  {K L : Type}
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [Algebra K ℂ] {Ab : AbelianVariety K} {Ext : VectorExtension Ab}
  {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
  {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {coef : K}
  (D : WeierstrassCurve.Affine ℤ)
  (data : MarkedArchClassical Ext emb sec coef (algebraMap ℚ K ((D.c₄ : ℚ)/12)))
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
  (hexp : Function.Surjective exp) (hinj : Function.Injective data.Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

 {p : ℕ} [Fact p.Prime] {Cp : Type} [NormedField Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ Ab.variety)
    (arrow : G ⟶ (∏ᶜ fun _ : I => Ab.variety)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I Ab.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints Ab.variety (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ b : ℕ)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType Ab.variety.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : PairIndex I → ℚ_[p])
    (coord : ∀ j, fieldRows (S j) L → L)
    (hb : 0 < b) (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
    (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
    (x : MarkParam I (PairIndex I) → ℚ_[p])

    [Nonempty I] (τ : L →ₐ[K] ℂ)
    (axisId : Fin Ext.degree) (degE : Ext.degree = 1) (hc : coef ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap Ab emb i)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hΩmat : (twistPeriods data.Λ data.quasi).det = twistTau)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (hI : ∃ y : K, y^2 = -1)
    (hr : 0 < r₀) (c b₀ : ℕ) (A₀ α₁ : ℝ) (ha₁' : 0 < α₁) (hA : 0 ≤ A₀)
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (hp : 1 ≤ p₁) 
    (chart : EllipticChart (Labels (upperMarks (I:=I))))
    (coeff : (Fin (2*r₀) → Col I (PairIndex I)) → ℚ) (hne : MvPolynomial.aeval (fun j => (choice j : ℂ)) poly ≠ 0)
    (read : ∀ y, continuousRationalFunctional ℂ coeff (markedSample r₀ (twistPeriods data.Λ data.quasi).adjugate y) =
      (twistPeriods data.Λ data.quasi).adjugate.det ^ r₀ * MvPolynomial.aeval y poly)
    [NormedAlgebra ℚ_[p] Cp]

    (hb₀' : 2*r₀+59 ≤ b₀) (ha₀' : b₀+8 ≤ a₀)
    (hα : α₁ ≤ exponent (Fintype.card (Col I (PairIndex I))) (2*r₀))
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ PairIndex I) (z₀ : I → ℚ)

    (one : A₀ = 1) (hf : MvPolynomial.aeval (projectMarks x) poly = 0)
    (targets : Set ImageTarget) (targetsData : ∀ t ∈ targets, ProbeTargetData t)
    (extend : ∀ t ∈ targets, t.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (run : rankStopSectionRaw D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀) :
    rankStopSectionGeo D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀ := by
  unfold rankStopSectionRaw at run
  unfold rankStopSectionGeo
  intro logp hlog hmul he rad hrad hu Rstar proj ext zC sC row col V tC gamma Ω bC w
    ht hg hcomp hsc hcent dcol j growth stop prev k₁ incMap hex hinc ha d H levels base pool deg forms
    seq q scale nz hq hdpool sample fields fin normal composite M size surG surB
    π φ i projected Q hQ β basis hβ hproj htor stable root hroot cop
  intro place Ωmat hΩ Ω₀ bb centralGamma ε₀ eF Wbase periods curve hpos hU hdet ha₀ hb₀ simple zeros C
    cA hca d₀ ix hd hex₀ hc₀ ha' hA' budget Emin equivMode P₀ flipC
    W₁ T₁ hw₀ hflow power M₀ sub V₀ hv₀ eqM good
  letI : place.IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).1
  letI : place.LiesOver (Ideal.span {(p : ℤ)}) := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.1
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.2
  letI := fin
  letI := normal
  letI := nz

  obtain ⟨prices,raw⟩ := run logp hlog hmul he rad hrad hu Rstar proj ext ht hg hcomp hsc hcent j growth stop prev
    incMap hex hinc seq q scale nz hq hdpool sample fields fin normal composite size surG surB
    Q hQ β basis hβ hproj htor stable root hroot cop W₁ T₁ hw₀ hflow power M₀ sub V₀ hv₀ eqM good
  obtain ⟨⟨plane⟩,bound⟩ := rankStopSectionPlane embL τ fields (mult:ℂ)
    (by exact_mod_cast (show mult ≠ 0 by omega)) ix M₀ _ V₀ eqM hv₀ seq scale.m_top r₀ x poly hf targets targetsData extend flux seed
  obtain ⟨A₁,payload⟩ := raw
  refine ⟨A₁,?_⟩
  refine rankStopSectionAssemble row col r₀ poly choice b j seq d₀ c eF b₀ a₀ A₀ α₁ ix p A₁ Wbase W₁ T₁ mult
    place K x τ fields (fun i => Q484.Height.ComplexFactor.sectionMatrix (mult:ℂ) ix (M₀ i)) sub 41 Ext emb sec coef axisId β root (rankStopTowerChars root d₀) L₁ axis z₀
    plane hf (V₀ * Matrix.diagonal (fun i => (chosenColumnFactor (mult:ℂ) (ix i))⁻¹)) ?_ prices payload
  rw [one]
  exact bound
#print axioms rankStopSectionRawActual
end Q484.Height
