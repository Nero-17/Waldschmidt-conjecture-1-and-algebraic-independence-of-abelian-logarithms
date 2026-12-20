import Q484.HeightFull.RankStopWavePaperReduction
import Q484.HeightFull.RankStopWaveFinishMarked
import Q484.HeightFull.RankPickedSpan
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
local instance actualSectionColumnsLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualSectionColumnsDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance torSectionColumnsPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
local notation "Kbar" => AlgebraicClosure ℚ
private theorem independentColumnsOverExtension
    {A D K T F : Type} [Field K] [CharZero K] [Field T] [CharZero T] [Field F] [CharZero F]
    [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra K T]
    {x : A → K} {y : D → T} (hx : AlgebraicIndependent ℚ x)
    (e : D → A) (he : Function.Injective e)
    (hy : ∀ j, y j = algebraMap K T (x (e j))) :
    AlgebraicIndependent F y := by
  let emb : K →ₐ[ℚ] T := { algebraMap K T with commutes' := fun r => by simp }
  run_tac do dbg_trace "LP_TACTIC 91"
  have eq : y = emb ∘ (x ∘ e) := funext hy
  run_tac do dbg_trace "LP_TACTIC 92"
  rw [eq]
  run_tac do dbg_trace "LP_TACTIC 93"
  exact ((hx.comp e he).map' (f := emb) emb.injective).extendScalars F

theorem rankStopWavePaperColumns
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (uniform : RankMilneRealUniformization) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (generate : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar] (τK : Kbar →ₐ[L] ℂ) (embK : Kbar →+* Cp),
      RankStopWaveReady W p hW P Cp τK embK)
    (sources : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      RankStopPicSource L g₂ g₃ ∧ ActionSubSplitInput L Kbar ∧
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧ ActionRankLimit L ∧
      (∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
        ActionJinFM jin ∧ ActionSilverman g₂ g₃ jin ∧ ActionSquareRigidity jin.X)) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      (∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
        (∀ᶠ u in 𝓝 0, L (e u) = u) ∧ q = L.comp (bernardiActualPoint W p.val)) ∧
      (∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      let s := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let t := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        (q (m • P i)) - 1 / (s (m • P i) : ℚ_[p.val])
      let σ := bernardiSum (R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12))
      let g := bernardiGridMark (bernardiUpperLog l) bernardiX (σ ∘ q) q P m t
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (algebraMap ℚ_[p.val] T ∘ Sum.elim
          (Sum.elim (fun i => q (m • P i)) t) g)) ∧
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear := by
  run_tac do dbg_trace "LP_TACTIC 157"
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  run_tac do dbg_trace "LP_TACTIC 158"
  obtain ⟨e,he,ea,R,d,q,l,h,eq,hl,hh,hu,hL,k,hk,run⟩ :=
    rankStopWavePaperReductionBatch W p hW addition localLog lattice P free Cp
      uniform unif fw multiply flux seed generate sources
  run_tac do dbg_trace "LP_TACTIC 161"
  have samples (m : ℕ) (hm : 0 < m) (hd : k ∣ m) := (run m hm hd).independent
  run_tac do dbg_trace "LP_TACTIC 162"
  refine ⟨e,he,ea,R,d,q,l,h,eq,hl,hh,hu,hL,?_,?_⟩
  · let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    refine ⟨k,hk,?_⟩
    intro m hm hd s t σ g T F _ _ _ _ _ _ _ _
    have marks := samples m hm hd
    simp only [rank63Frame] at marks
    rw [(project_bernardiGridFrame _ _ _ _ _ _ _ _).1] at marks
    let f : (I ⊕ I) ⊕ PairIndex I → MarkIndex I (PairIndex I) :=
      Sum.elim (Sum.elim (fun i => Sum.inl (i,0)) (fun i => Sum.inl (i,1))) Sum.inr
    have hf : Function.Injective f := by
      rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
    refine independentColumnsOverExtension (T:=T) (F:=F) marks f hf ?_
    intro z
    rcases z with (i | i) | i <;> simp [f,g,σ,t,s,markedOrbitS,map_nsmul,nsmul_eq_mul,R₀]
  run_tac do dbg_trace "LP_TACTIC 176"
  letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
  run_tac do dbg_trace "LP_TACTIC 177"
  letI compact := rankStandardTopologyCompact W p hW
  run_tac do dbg_trace "LP_TACTIC 178"
  letI sep := rankStandardTopology W p rfl
  run_tac do dbg_trace "LP_TACTIC 179"
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  run_tac do dbg_trace "LP_TACTIC 180"
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  run_tac do dbg_trace "LP_TACTIC 181"
  have hq : Tendsto q (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) :=
    ((bernardi_actual_log W p.val d origin).1.comp (show Tendsto (bernardiActualPoint W p.val)
      (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) from tendsto_comap)).congr'
        (eq.mono fun _ he => he.symm)
  run_tac do dbg_trace "LP_TACTIC 185"
  have nz : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0), A ≠ 0 → q A ≠ 0 := by
    filter_upwards [eq,(bernardi_actual_log W p.val d origin).2] with A heq hA hn
    rw [heq]
    obtain ⟨b,_,_,hb⟩ := hA hn
    intro hzero
    rw [hzero,BernardiAnalytic.zero_w,zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  run_tac do dbg_trace "LP_TACTIC 192"
  obtain ⟨k',hk',indep⟩ := bernardi_project_independent ℚ p.val (bernardiActualPoint W p.val) l hl
    bernardiX h q (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _) hh hq nz W.b₂ P
    (fun m hm i j => ⟨cm_point_free free i m hm, cm_point_sum_free free i j m hm⟩)
  run_tac do dbg_trace "LP_TACTIC 197"
  have raw := samples (k*k') (Nat.mul_pos hk hk') (dvd_mul_right k k')
  run_tac do dbg_trace "LP_TACTIC 198"
  have heights := indep (k*k') (Nat.mul_pos hk hk') (dvd_mul_left k' k)
    (fun i => (markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ)) ((k*k') • P i) : ℚ_[p.val])) raw
  run_tac do dbg_trace "LP_TACTIC 200"
  obtain ⟨B,linear,hB,hlinear⟩ := rankTensorPolar hh q
  run_tac do dbg_trace "LP_TACTIC 201"
  refine ⟨B,linear,hB,hlinear,?_⟩
  run_tac do dbg_trace "LP_TACTIC 202"
  intro T F _ _ _ _ _ _ _ _
  let reindex := Equiv.sumCongr (Equiv.refl I) (pairIndexEquiv I)
  run_tac do dbg_trace "LP_TACTIC 204"
  have independent : AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
      (fun z : PairIndex I => algebraMap ℚ_[p.val] T (heightPolar h (P z.val.1) (P z.val.2)))) := by
    refine independentColumnsOverExtension (T:=T) (F:=F) heights reindex reindex.injective ?_
    intro i
    cases i with
    | inl i => rfl
    | inr j => exact congrArg (algebraMap ℚ_[p.val] T) (bernardiGridHeight_apply h P j).symm
  run_tac do dbg_trace "LP_TACTIC 211"
  refine ⟨independent,?_⟩
  unfold RankSpanStatement
  run_tac do dbg_trace "LP_TACTIC 213"
  intro J _ _ _ pivot
  run_tac do dbg_trace "LP_TACTIC 214"
  exact rankFineRestrictionSpan P (heightPolar h) q hh.polar.1 independent pivot
    (fun i => (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P i) B linear
    (fun i j => hB (P i) (P j)) (fun i => hlinear (P i))

#print axioms rankStopWavePaperColumns
end Q484.HeightFull
