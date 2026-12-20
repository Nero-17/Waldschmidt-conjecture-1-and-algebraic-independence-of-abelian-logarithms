import Q484.HeightFull.RankStopSectionSite
import Q484.HeightFull.RankStopSectionRowLayer
import Q484.HeightFull.RankStopSectionRowImages
import Q484.HeightFull.RankStopSectionAt
import Q484.HeightFull.RankStopSectionAssemble
import Q484.HeightFull.RankStopSectionLeft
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
local instance sectionLayerSiteFin : ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
def rankStopSectionLayerSite  {K L : Type}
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

 {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp]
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
    (heEmb : emb ≫ projection (Fin 3) K = Ab.variety.hom) (A₀' : Fin 5 → K)
    (model : VectorAffineModel emb A₀') (t : I → K) (imag : K) (ε : ℝ) (extra : ℕ)
    : Prop :=
    ∀ logp : ℚ_[p] → ℚ_[p], logp p = 0 →
      (∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y) →
      (∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (NormedSpace.exp y) = y) →
    ∀ rad : ℝ, (∀ j, ‖logp (dRatio j / Θ j) + tq j‖ < rad) →
      rad < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) →
    ∀ Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
    ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j)) →
    (∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [FiniteDimensional K M]
        [Algebra M L] [IsScalarTower K M L],
      ∃ σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* Cp,
      (∀ place (a : K), σ place (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ place, markedPlace ((σ place).comp (algebraMap M L)) = place.val) ∧
      ∀ place j, σ place (coord j (mapFieldPoints (v ≫ Pi.π S j) (restrictPoints G (fieldPointArrow K L) Rstar))) /
          localMap (smallS j * Θ j * NormedSpace.exp (-tq j)) =
          localMap (NormedSpace.exp (logp (dRatio j / Θ j) + tq j))) →
    let zC := fun i => log (weierstrassBasePoint W L (P i))
    let sC := fun i => -2 * data.X (zC i) / data.Y (zC i)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let V := fun j : PairIndex I => value j (embed j (mapFieldPoints (v ≫ Pi.π S j)
      (restrictPoints G (fieldPointArrow K L) Rstar))) (zC (row j))
    let tC := fun i => data.ζ (zC i) - 1 / sC i
    let gamma := fun j => twistLiftGamma row tC (zC ∘ col) V j + a j * twistTau
    let Ω := twistPeriods data.Λ data.quasi
    let bC := twistLiftColumns zC tC
    let w := twistStoppedVector row col 1 Ω (twistLiftColumns (fun i => mult • zC i) (fun i => mult • tC i)) (mult • gamma) 0
    (∀ i, tC i - data.ζ (zC i) = -(1 / sC i)) →
    (∀ j, Complex.exp (gamma j - tC (row j) * zC (col j)) = V j) →
    twistComparison Ω row bC (data.ζ ∘ (zC ∘ col)) (zC ∘ col) gamma twistTau (twistV Ω bC) (-gamma) Ω.adjugate Ω.adjugate →
    w .scalar ≠ 0 → (∀ j, w (.center j) = mult • gamma j) →
    let dcol := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    ∀ j : ℕ → ℕ, Tendsto (fun t => stageSize dcol (level b dcol t) (j t)) atTop atTop →
      (∀ᶠ t in atTop, markStopped r₀ dcol w (cutoff b t) (level b dcol t) (j t)) →
      (∀ᶠ t : ℕ in atTop, ∀ i < j t,
        cutoff b t i ≤ ((2^((stageSize dcol (level b dcol t) (j t))^4) : ℕ) : ℤ) ∧
        stageError dcol (level b dcol t) i ≤ ((2:ℝ)^(2*(stageSize dcol (level b dcol t) (j t))^5))⁻¹) →
    let k₁ := 2*r₀
    ∀ (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
      (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y),
    (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) →
    let ha := torsionCountOfPeriods W exp data.Λ hexp hinj exactness
    let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    let H := cutoff b
    let levels := level b d
    let base := fun _ : Fin (2*r₀) => (Col.scalar : Col I (PairIndex I))
    let pool := scaledPool b j
    letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime :=
      fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
    let deg := fun t => degree b t (j t)
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀))
      (pureCoordinates (2*r₀) w) (H t) (stageError d (levels t)) (j t)
    ∀ (seq q : ℕ → ℕ) (scale : PaperScale seq deg) (nz : ∀ t, NeZero (seq t ^ k₁))
      (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ (seq t ^ k₁)),
    letI := nz
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt base (pureCoordinates (2*r₀) w) (forms t) (pool t) p k₁
        (stageSize d (levels t) (j t)) (q t)) →
    ∀ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground ≤ fields t ∧ IsColumnComposite G Ab.variety (seq t ^ k₁) Rstar ground (fields t)) →
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    (∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
      (seq t : ℝ) ^ (k₁ * (labelExponent I + 2) + 1)) →
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G))) →
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L Ab.variety))) →
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let projected := realizedProjection π φ
    ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) Rstar)
      (β : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints Ab.variety (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁)))
    ,
      (∀ t z, β t z = algebraicBettiBasis W L exp data.Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _))
        (centerRestrict (seq t ^ k₁) identify (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L Ab.variety) z))) →
      (∀ t z, (basis t z).1 = coordinateKilledBy (seq t ^ k₁) I
        (algebraicBettiBasis W L exp data.Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection (seq t ^ k₁) projected (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z)))
      → (∀ t z w, torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z =
          torsionProjection (seq t ^ k₁) i w →
        (basis t z).2 = coordinateKilledBy (seq t ^ k₁) (PairIndex I)
          (canonicalBettiRoot L (seq t ^ k₁) (NeZero.ne _)) w) →
    RankStopStable (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (1/((mult:ℤ):ℂ)) r₀ w H j levels →
    ∀ root : ∀ t, ZMod (seq t ^ k₁) ≃+ killedBy (seq t ^ k₁) (Additive (fields t)ˣ),
    (∀ t, ((τ.comp (fields t).val).restrictScalars ℚ) ((root t 1).val.toMul : fields t) =
        Complex.exp (2 * Real.pi * Complex.I / ((seq t ^ k₁ : ℕ):ℂ))) →
    (∀ᶠ t in atTop, mult.Coprime (seq t ^ k₁)) →
    let place := markedPlace (embL.comp (algebraMap K L))
    letI : place.IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).1
    letI : place.LiesOver (Ideal.span {(p : ℤ)}) := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.1
    letI := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.2
    let Ωmat := twistPeriods data.Λ data.quasi
    let hΩ : Ωmat.adjugate.det ≠ 0 := (twist_det _ hΩmat).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame Ωmat.adjugate hΩ
    let bb := twistLiftColumns (fun i => mult • zC i) (fun i => mult • tC i)
    let centralGamma := mult • gamma
    let ε₀ := 1 / ((mult : ℤ) : ℂ)
    let eF := 2*r₀*(labelExponent I+2)+1
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    let periods := data.periods
    let curve := chosenTowerChart (J:=(fun _ : I ⊕ (Fin 2 ⊕ Fin 2) => Empty)) Ext emb sec coef (algebraMap ℚ K ((D.c₄ : ℚ)/12)) data hζ
    let hpos : 0 < mult := lt_of_lt_of_le (by decide : 0 < (2:ℕ)) hm
    let hU := (rankStopActualPeriod data hΩmat).1
    let hdet := (rankStopActualPeriod data hΩmat).2.1
    let ha₀ := (rankStopActualPeriod data hΩmat).2.2.1
    let hb₀ := (rankStopActualPeriod data hΩmat).2.2.2
    let simple := (rankStopActualChart (J:=(fun _ : I ⊕ (Fin 2 ⊕ Fin 2) => Empty)) data hζ).1
    let zeros := (rankStopActualChart (J:=(fun _ : I ⊕ (Fin 2 ⊕ Fin 2) => Empty)) data hζ).2
    let C := 2*b₀+a₀+200
    let cA : ℝ := ((C+146:ℕ):ℝ)
    let hca : ((C+131:ℕ):ℝ) ≤ cA := by unfold cA; exact_mod_cast (show C+131 ≤ C+146 by omega)
    let d := Fintype.card (Col I (PairIndex I))
    let ix := (Fintype.equivFin (Col I (PairIndex I))).symm
    let hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
    let hex : 0 < exponent d (2*r₀) := by unfold exponent; positivity
    let hc₀ : 0 < gridDenominator row col r₀ poly choice := (fixed_grid_denominator row col r₀ poly choice).choose_spec.1
    let ha' : 43 ≤ ((C+130:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) C)]
    let hA' : ((C+130:ℕ):ℝ)+1 ≤ cA := by push_cast at hca ⊢; linarith

    let budget := cA+2
    let Emin := cA+4
    let equivMode := (modeColumns I).trans ix.symm
    let P₀ := fullPeriods ix.symm Ωmat bb centralGamma
    let flipC := columnFlip ∘ ix
    (∀ (W T₁ : PowerSeries ℚ) (hw₀ : Q484.HeightDisk.LongWEquation Wbase W)
      (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
      (power : ℕ) (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
      (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r₀) → Fin d) → ZMod (seq i^(2*r₀))))
      (V : Matrix (Fin d) (Fin d) ℂ),
      (∀ i, V * M i = 1) →
      (∀ i, M i = jetSymbol (algebraicMatrix equivMode (fun i j => chart.ζ (chart.q i j)) chart.q P₀ flipC)) →
      (∀ᶠ i in atTop,
      let m := seq i
      letI := nz i
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField K (fields i)
      let τ := (τ.comp (fields i).val).restrictScalars ℚ
      let h := fun v : Fin (2*r₀) → Fin d => τ (pureCoordinates (2*r₀)
        (Q484.HeightGrid.direction I (PairIndex I) F) (ix ∘ v))
      (sub i).index = m ∧
      (∀ [Fintype (sub i)], sampledBounds (globalFullTransform (fun _ : Fin (2*r₀) => M i) h)
        m (2*r₀) (m^(2*r₀)) (sub i)) ∧
      chosenStageModelData ix row col r₀ poly choice 5 Ω Ωmat.adjugate hΩ hU power m (sub i)
        (Q484.Scales.degree b i (j i) : ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) ∧
      1 ≤ (m:ℝ) ∧ (∀ x y, ‖M i x y‖ ≤ (m:ℝ)) ∧ (∀ x y, ‖V x y‖ ≤ (m:ℝ)) ∧
      actualLeftData ix chart equivMode P₀ flipC (M i) m (sub i)) →

    rankStopSectionRowLayer p place
      ⟨Ab,Ext,emb,inferInstance,heEmb,sec,hs,axisId,coef,hc,A₀',model⟩
      data mult ix chart exp t imag r₀ ε extra (fun i => mult • zC i) (fun i => mult • tC i) centralGamma seq τ fields β root Wbase W T₁ Cp x z₀)

theorem rankStopSectionLayerSiteActual  {K L : Type}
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

 {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp]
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
    (heEmb : emb ≫ projection (Fin 3) K = Ab.variety.hom) (A₀' : Fin 5 → K)
    (model : VectorAffineModel emb A₀')  (imag : K) (ε : ℝ) (extra : ℕ)

    (hD : D.Δ ≠ 0) (pts : I → (D.map (Int.castRingHom ℚ)).Point)
    (free : LinearIndependent ℤ pts) (m : ℕ) (hm' : 0 < m)
    (himag : algebraMap K ℂ imag = Complex.I)
    (hg₂ : algebraMap K ℂ (algebraMap ℚ K ((D.c₄ : ℚ)/12)) = chart.g₂)
    (hy : ∀ (i : I) (j : upperMarks i), algebraMap K ℂ
      (markedY (rankFrameImage D hD K (m • pts j.val))) = chart.Y (chart.q (.inl i) j)) :
    let t := algebraMap ℚ K ∘ rankStopSectionY D (fun i => m • pts i)
    rankStopSectionLayerSite D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀ heEmb A₀' model t imag ε extra →
    rankStopSectionSite D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀ heEmb A₀' model t imag ε extra := by
  intro t run
  unfold rankStopSectionLayerSite at run
  unfold rankStopSectionSite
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


  have source := run logp hlog hmul he rad hrad hu Rstar proj ext ht hg hcomp hsc hcent j growth stop prev
    incMap hex hinc seq q scale nz hq hdpool sample fields fin normal composite size surG surB
    Q hQ β basis hβ hproj htor stable root hroot cop W₁ T₁ hw₀ hflow power M₀ sub V₀ hv₀ eqM good


  exact rankStopSectionRowLayerActual p place
    ⟨Ab,Ext,emb,inferInstance,heEmb,sec,hs,axisId,coef,hc,A₀',model⟩ data mult ix chart exp t imag r₀ ε extra
    (fun i => mult • zC i) (fun i => mult • tC i) centralGamma seq τ fields β root Wbase W₁ T₁ Cp x z₀
    (fun l => rankStopSectionRowImages D hD pts free m hm' imag himag τ (fields l) chart hg₂ hy)
    hroot source
#print axioms rankStopSectionLayerSiteActual
end Q484.Height
