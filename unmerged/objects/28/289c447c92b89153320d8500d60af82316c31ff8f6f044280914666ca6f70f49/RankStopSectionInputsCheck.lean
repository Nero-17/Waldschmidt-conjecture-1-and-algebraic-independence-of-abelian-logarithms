import Q484.HeightFull.RankStopSectionInputs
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
open Matrix Q484.HeightDisk Q484.Arch Q484.ReceivingFull Q484.PositiveSection Q484.ChartPhysical Q484.FourierCut Q484.Local Q484.NodeVary Q484.QuantTheta Q484.Signed.Direct Q484.HeightGrid.Direct
attribute [local instance] sectionAlgebra
set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 8192
variable {I : Type} [LinearOrder I] [Fintype I]
local instance sectionInputsActualFin : ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
theorem rankStopSectionInputsCheck  {K L : Type}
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
    (hp : 1 ≤ p₁) (Ccut : ℝ) (hcut₀ : 1 ≤ Ccut)
    (chart : EllipticChart (Labels (upperMarks (I:=I))))
    (coeff : (Fin (2*r₀) → Col I (PairIndex I)) → ℚ) (hne : MvPolynomial.aeval (fun j => (choice j : ℂ)) poly ≠ 0)
    (read : ∀ y, continuousRationalFunctional ℂ coeff (markedSample r₀ (twistPeriods data.Λ data.quasi).adjugate y) =
      (twistPeriods data.Λ data.quasi).adjugate.det ^ r₀ * MvPolynomial.aeval y poly)
    [NormedAlgebra ℚ_[p] Cp]

    (hb₀' : 2*r₀+59 ≤ b₀) (ha₀' : b₀+8 ≤ a₀)
    (hα : α₁ ≤ exponent (Fintype.card (Col I (PairIndex I))) (2*r₀))
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ PairIndex I) (z₀ : I → ℚ)

    (chosenTowerSupply : ∀ {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [Nonempty (MarkParam I (PairIndex I))]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : (PairIndex I) → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c eF b₀ a₀ : ℕ) (A₀ cA α₁ : ℝ) (ha : 0 < α₁) (hex : 0 < exponent d (2*r))
    (hA : 0 ≤ A₀) (ix : Fin d ≃ Col I (PairIndex I)) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) (ha' : 43 ≤ ((2*b₀+a₀+200+130:ℕ):ℝ)) (hA' : ((2*b₀+a₀+200+130:ℕ):ℝ)+1 ≤ cA) 
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (p₁ u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (hv : 154 ≤ v₀)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I (PairIndex I) → E₀)
    {K : Type} [Field K] [Algebra L K]
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
    (Ccut : ℝ)
    {Ab : AbelianVariety L} (Ext : VectorExtension Ab)
    (emb : Ab.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion emb]
    (sec : ∀ i, standardObject Ab emb i ⟶ Ext.total)
    (coef : L) (axisId : Fin Ext.degree)
    (β₀ : ∀ i, killedBy (seq i^(2*r)) (Ab.pointsOver (fields i)) ≃+
      ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (chars : ∀ i, Multiplicative (Fin d → ZMod (seq i^(2*r))) →
      Multiplicative (Fin d → ZMod (seq i^(2*r))) →* (fields i)ˣ)
    (hb : 2*r+59 ≤ b₀) (ha₀' : b₀+8 ≤ a₀)
    (hα : α₁ ≤ exponent d (2*r)) (hcut : 1 ≤ Ccut)
    (h1 : IsIntegral ℤ Wbase.a₁) (h2 : IsIntegral ℤ Wbase.a₂)
    (h3 : IsIntegral ℤ Wbase.a₃) (h4 : IsIntegral ℤ Wbase.a₄) (h6 : IsIntegral ℤ Wbase.a₆)
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ (PairIndex I)) (z₀ : I → ℚ)
    (source : chosenTowerInputs row col r f a b j seq d c eF b₀ a₀ A₀ α₁ ix p Wbase W T₁ n
      place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars L₁ axis z₀),
    rankStopTowerData row col r f a b j seq d power budget C₁ E Cside scale hr hd c (2*b₀+a₀+200) eF A₀ cA ((b₀+a₀+271:ℕ):ℝ) α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv 0 place L x τK fields M sub Ccut Ext emb sec coef axisId β₀ roots chars)
    (run : rankStopSectionInputs D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp Ccut hcut₀ chart coeff hne read hb₀' ha₀' hα L₁ axis z₀) :
    rankStopSectionTower D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c (2*b₀+a₀+200) A₀ ((b₀+a₀+271:ℕ):ℝ) α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp 0 Ccut hcut₀ chart coeff hne read := by
  unfold rankStopSectionInputs at run
  unfold rankStopSectionTower
  intro logp hlog hmul he rad hrad hu Rstar proj ext zC sC row col V tC gamma Ω bC w
    ht hg hcomp hsc hcent dcol j growth stop prev k₁ incMap hex hinc ha d H levels base pool deg forms
    seq q scale nz hq hdpool sample fields fin normal composite M size surG surB
    π φ i projected Q hQ β basis hβ hproj htor stable root hroot cop
  intro place Ωmat hΩ Ω₀ bb centralGamma ε₀ eF Wbase periods curve hpos hU hdet ha₀ hb₀ simple zeros
    cA hca d₀ ix hd hex₀ hc₀ ha' hA' budget Emin equivMode P₀ flipC
    W₁ T₁ hw₀ hflow power M₀ sub V₀ hv₀ eqM good C₁ zz EE v₀ Cside _ hv
    _ _ _ _ _ _
  letI : place.IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).1
  letI : place.LiesOver (Ideal.span {(p : ℤ)}) := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.1
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.2
  letI := fin
  letI := normal
  letI := nz

  have int (a : ℤ) : IsIntegral ℤ (Int.castRingHom ℚ a) := isIntegral_algebraMap
  refine chosenTowerSupply row col r₀ poly choice b j seq d₀ power budget C₁ EE Cside scale hr hd c eF b₀ a₀
    A₀ cA α₁ ha₁' hex₀ hA ix p hc₀ ha' hA' Ω₀ Ωmat.adjugate hΩ hU p₁ u₀ v₀ hu₀ ha₁ Wbase W₁ T₁ hw₀ hflow
    (K₀:=fun _ => Empty) mult hpos hdet periods ha₀ hb₀ curve simple zeros hp hv place K x τ fields M₀ sub
    Ccut Ext emb sec coef axisId β root (rankStopTowerChars root d₀) hb₀' ha₀' hα hcut₀
    (int D.a₁) (int D.a₂) (int D.a₃) (int D.a₄) (int D.a₆) L₁ axis z₀ ?_
  exact run logp hlog hmul he rad hrad hu Rstar proj ext ht hg hcomp hsc hcent j growth stop prev
    incMap hex hinc seq q scale nz hq hdpool sample fields fin normal composite size surG surB
    Q hQ β basis hβ hproj htor stable root hroot cop W₁ T₁ hw₀ hflow power M₀ sub V₀ hv₀ eqM good
#print axioms rankStopSectionInputsCheck
end Q484.Height
