import Q484.HeightFull.RankStopActualBostPeriod
import Q484.HeightFull.RankStopWaveExactMultiples
import Q484.HeightFull.RankStopWaveSectionBase
import Q484.HeightFull.RankStopWaveReady
import Q484.HeightFull.RankStopWaveSectionFields
import Q484.HeightFull.RankStopWaveFinishTorRaw
import Q484.HeightFull.RankStopWaveAlignedApply
import Q484.HeightFull.RankStopWaveSectionApply
import Q484.HeightFull.ActionRankFields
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
local instance actualDirectionExactLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualDirectionExactDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance torDirectionExactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem rankStopWaveFinishTorCitedExactBatch
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p.val : ℤ)})]

    (pic : RankStopPicSource L g₂W g₃W)
    (hI : ∃ y : L, y^2 = -1)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (uniform : RankMilneRealUniformization)
    (descent : ActionSubReferences L K)
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L)
    (lower : ∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R K)

    (curveData : PicBostData g₂W g₃W)
    (unif : entry75ShortUniformization)
    (supply : letI : (SW).IsElliptic := rankShortField W hW L
      ∀ {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e],
      e ≫ projection (Fin 3) L = A.variety.hom →
      Set.range e = ↑(vectorCubicSet (SW).a₄ (SW).a₆) →
      (∀ σ : L →+* ℂ, ∃ P, SignedPointPeriod ((W.map (Int.castRingHom L)).map σ) P) →
      letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
      ∀ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
        (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
        (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
        (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ X in comap (bernardiActualPoint W p.val) (𝓝 0),
        q X = bernardiActualLog W p.val d (bernardiActualPoint W p.val X)) →
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l →
      BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h →
      ∃ U₀ ∈ 𝓝 (0 : bernardiFibre W p), ∃ V ∈ 𝓝 (0 : ℚ_[p.val]),
      ∀ φ₀ : A.points →+ (markedShort g₂W g₃W).Point,
      Function.Injective φ₀ → ∀ sur : Function.Surjective (fun x : A.points => φ₀ x),
      (∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) →
      ∀ E : VectorExtension A, E.universal → E.degree = 1 →
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆] →
      ∀ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → L) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) → c k ≠ 0 →
        VectorArchReadout e E t c k →
        Nonempty (∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂W) →
        letI := markedArchElliptic g₂W g₃W;
        ∀ data : MarkedArchClassical E e t (c k) g₂W,
      ∀ injΛ : Function.Injective (fun x => data.Λ x),
      ∀ period : PeriodPair, (∀ z, data.S z = 0 ↔ z ∈ period.lattice) →
      0 < (data.periods.a / data.periods.b).im →
      data.X = FW.wp data.periods →
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) →
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) →
    ∀ u : A.pointsOver ℂ ≃+ (((markedShort g₂W g₃W).baseChange L).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂W g₃W).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂W g₃W).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂W g₃W)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) →
    (∀ z, data.S z = 0 ↔ proj z = 0) →
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) → Function.Surjective proj →
    ∀ (lg : (markedShort g₂W g₃W).Point → ℂ) (extn : SigmaExtension (markedShort g₂W g₃W).Point L),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a) →
      (∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)) →
    ∃ threshold : ℕ, 0 < threshold ∧ RankStopWaveFinishTorEnd W p hW q P U₀ V R l E e t (c k) data φ₀ sur injΛ u proj lg Cp τK D threshold) :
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
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
        rank63ExactBatch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
          (rank63Frame W p.val R₀ l q P m) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  letI : (SW).IsElliptic := rankShortField W hW L
  obtain ⟨input,g,comm,smooth,connected,actual⟩ :=
    rankStopActualBostPeriod (I:=I) (L:=L) W hW p.val Cp (curveData (rankShortField W hW L)).1 (curveData (rankShortField W hW L)).2 lattice unif chainActionArchSigma
  let A := vectorCubicAbelianClassical (SW).a₄ (SW).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding (SW).a₄ (SW).a₆
  letI : IsClosedImmersion e := (actionArchCommon g₂W g₃W).1
  have heEmb : e ≫ projection (Fin 3) L = A.variety.hom := (actionArchCommon g₂W g₃W).2.1
  have image : Set.range e = ↑(vectorCubicSet (SW).a₄ (SW).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  letI grp : ∀ w, IsTopologicalAddGroup (bernardiFibre W w) :=
    fun w => rankStandardTopologyGroup W w rfl (addition W w hW)
  letI compact : ∀ w, CompactSpace (bernardiFibre W w) :=
    fun w => rankStandardTopologyCompact W w hW
  letI sep : ∀ w, TotallySeparatedSpace (bernardiFibre W w) :=
    fun w => rankStandardTopology W w rfl
  obtain ⟨exp₀,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,_⟩ :=
    rank_external_joint W p hW addition localLog lattice (rankStopSigmaOfArch chainActionArchSigma) P free
  obtain ⟨U₀,hU,V,hV,endpoint⟩ := supply (A:=A) e heEmb image input R d q l h hq hl hn
  obtain ⟨E,t,c,data,hζ,hX,hor,geom⟩ :=
    rankStopWaveFinishTorUniform W p hW q P U₀ V R l (A:=A) e Cp place
      (rankStopWaveFinishTorPic (I:=I) (A:=A) (g₂:=g₂W) (g₃:=g₃W) e heEmb image p.val Cp actual pic)
      hI τK D uniform descent complement inverse lower actual endpoint
  refine ⟨exp₀,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,?_⟩
  obtain ⟨log,cont,_,eq⟩ := hL
  exact rankStopWaveExactMultiples W p hW addition q P free ⟨log,cont,eq⟩ hU hV
    (fun w => rfl) d hq l hl h hn data hζ hX hor entry75LegendreGlobal chainSelectDlmf geom

#print axioms rankStopWaveFinishTorCitedExactBatch

theorem rankStopWaveSectionBaseExactBatch
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (uniform : RankMilneRealUniformization) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (targets : Set ImageTarget) (targetsData : ∀ target ∈ targets, ProbeTargetData target)
    (ext : ∀ target ∈ targets, target.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (sources : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar] (τK : Kbar →ₐ[L] ℂ) (embK : Kbar →+* Cp)
      (hI : ∃ y : L, y^2 = -1)
      (_ : ∀ x : Kbar, x ^ twistOrder p.val = 1 → ∃ y : L, algebraMap L Kbar y = x)
      (_ : markedPlace (embK.comp (algebraMap L Kbar)) ≠ ⊥),
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      RankStopPicSource L g₂ g₃ ∧ ActionSubReferences L Kbar ∧
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧ ActionRankLimit L ∧
      PicBostData g₂ g₃ ∧
      RankStopWaveReady W p hW P Cp τK embK) :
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
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
        rank63ExactBatch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
          (rank63Frame W p.val R₀ l q P m) := by
  let embK : Kbar →+* Cp := (IsAlgClosed.lift : Kbar →ₐ[ℚ] Cp).toRingHom
  obtain ⟨L,nf,alg,gal,τK,hI,roots,hPlace,hmax,hover⟩ := actionRankFields p.val Cp embK
  obtain ⟨pic,descent,complement,inverse,lower,extend,descend,curveData,
    run⟩ := sources L τK embK hI roots hPlace
  let D : IntermediateField L Kbar := ⊥
  letI : FiniteDimensional L D := by unfold D; infer_instance
  have aligned : RankStopWaveAligned W p hW P Cp τK D :=
    rankStopWaveSectionApply W p hW P Cp τK D embK fw hI extend descend
      multiply targets targetsData ext flux seed roots hPlace
      (rankStopWaveReadyApply W p hW P Cp τK D embK fw hI run)
  have full : RankStopWaveFinishTorRun W p hW P Cp τK D :=
    rankStopWaveAlignedApply W p hW addition P Cp τK D aligned
  exact rankStopWaveFinishTorCitedExactBatch W p hW addition localLog lattice P free Cp
    (markedPlace (embK.comp (algebraMap L Kbar))) pic hI τK D uniform descent complement
    inverse lower curveData unif
    (rankStopWaveFinishTorSupply W p hW P Cp τK D free full)

#print axioms rankStopWaveSectionBaseExactBatch
end Q484.HeightFull

