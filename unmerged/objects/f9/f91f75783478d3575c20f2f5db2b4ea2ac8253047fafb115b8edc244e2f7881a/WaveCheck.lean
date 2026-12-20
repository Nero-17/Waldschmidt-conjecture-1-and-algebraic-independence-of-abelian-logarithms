import Q484.HeightFull.RankStopMassData
import Q484.HeightFull.RankStopPaidLeft
import Q484.HeightFull.RankStopPaidStable
import Q484.HeightFull.RankStopActualFrame
import Q484.HeightFull.RankStopActualPlace
import Q484.HeightFull.RankStopWaveField
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I]

open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
open Q484.HeightGrid.Direct Q484.ReceivingFull Q484.PositiveSection
open Q484.Height.ComplexFactor
local instance actualWaveStableFinite {T : Type} [LinearOrder T] [Fintype T] :
    ∀ i, Fintype (Labels (upperMarks (I := T)) i) := modeLabelsFintype
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.HeightFull Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
theorem rankStopActualWaveStable (run : ∀ [Nonempty I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (r : ℕ)
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (hb : 0 < b) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r)  (c C eF : ℕ) (A₀ cM α₁ : ℝ) (ha : 0 < α₁) 
    (hA : 0 ≤ A₀)  (p : ℕ) [Fact p.Prime]
      
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (Ωmat : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ωmat.adjugate.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, Ωmat.adjugate *ᵥ periodPair v = periodPair (Ωmat.adjugate.det • Ω.symm v))
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : Ωmat.adjugate.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (s₀ : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I (PairIndex I) → E₀)
    {K : Type} [Field K] [Algebra L K]
    : ∀ (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (imag : L) (himag : algebraMap L ℂ imag = Complex.I)
    (size : letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
            ∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
              Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^eF)
    (Ccut : ℝ) (hcut₀ : 1 ≤ Ccut) (hΩmat : Ωmat.det = twistTau) (bb : I → Fin 2 → ℂ) (centralGamma : (PairIndex I) → ℂ) (u : ℂ)
    (chart : EllipticChart (Labels (upperMarks (I:=I)))) (ε₀ : ℂ)
    (coeff : (Fin (2*r) → Col I (PairIndex I)) → ℚ) (hne : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ coeff (markedSample r Ωmat.adjugate z) =
      Ωmat.adjugate.det ^ r * aeval z f)
    (q : ℕ → ℕ) (prime : ℕ) (grow : Tendsto seq atTop atTop),
    let row := fun p : (PairIndex I) => p.val.1
    let col := fun p : (PairIndex I) => p.val.2
    let w := markNormalized (fun p : PairIndex I => p.val.1) (fun p => p.val.2) 1 1 Ωmat.adjugate
      (fun i => (twistV Ωmat bb i 0, twistV Ωmat bb i 1)) (-centralGamma + 0) 0 0
    let nword := Fintype.card (MarkWord I (PairIndex I) (2*r))
    let lvl := fun t => stageSize nword (level b nword t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError nword (level b nword t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError nword (level b nword t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    RankStopStable row col ε₀ r w (cutoff b) j (level b nword) →
    (∀ᶠ t in atTop, markStopped r nword w (cutoff b t) (level b nword t) (j t)) →
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t)) →

    ∀ (nz : ∀ t, NeZero (seq t ^ (2*r))) (hq : ∀ t, q t ∣ seq t ^ (2*r))
      (hdpool : ∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)),
    let cA : ℝ := ((C+146:ℕ):ℝ)
    let hca : ((C+131:ℕ):ℝ) ≤ cA := by unfold cA; exact_mod_cast (show C+131 ≤ C+146 by omega)
    let d := Fintype.card (Col I (PairIndex I))
    let ix := (Fintype.equivFin (Col I (PairIndex I))).symm
    let hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
    let hex : 0 < exponent d (2*r) := by unfold exponent; positivity
    let hc₀ : 0 < gridDenominator row col r f a := (fixed_grid_denominator row col r f a).choose_spec.1
    let ha' : 43 ≤ ((C+130:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) C)]
    let hA' : ((C+130:ℕ):ℝ)+1 ≤ cA := by push_cast at hca ⊢; linarith

    let budget := cA+2
    let Emin := cA+4
    let e := (modeColumns I).trans ix.symm
    let P₀ := fullPeriods ix.symm Ωmat bb centralGamma
    let s := columnFlip ∘ ix
    (∀ (power : ℕ) (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
      (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
      (V : Matrix (Fin d) (Fin d) ℂ),
      (∀ i, V * M i = 1) →
      (∀ i, M i = jetSymbol (algebraicMatrix e (fun i j => chart.ζ (chart.q i j)) chart.q P₀ s)) →
      (∀ᶠ i in atTop,
      let m := seq i
      letI := nz i
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let τ := (τK.comp (fields i).val).restrictScalars ℚ
      let h := fun v : Fin (2*r) → Fin d => τ (pureCoordinates (2*r)
        (Q484.HeightGrid.direction I (PairIndex I) F) (ix ∘ v))
      (sub i).index = m ∧
      (∀ [Fintype (sub i)], sampledBounds (globalFullTransform (fun _ : Fin (2*r) => M i) h)
        m (2*r) (m^(2*r)) (sub i)) ∧
      chosenStageModelData ix row col r f a 5 Ω Ωmat.adjugate hΩ hU power m (sub i)
        (Q484.Scales.degree b i (j i) : ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) ∧
      1 ≤ (m:ℝ) ∧ (∀ x y, ‖M i x y‖ ≤ (m:ℝ)) ∧ (∀ x y, ‖V x y‖ ≤ (m:ℝ)) ∧
      actualLeftData ix chart e P₀ s (M i) m (sub i)) →
    ∀ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E → ∀ hv : 154 ≤ v₀,
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) → C₁ ≤ z → 6*z+1 ≤ E →
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) →
    rankStopMassData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ (A:=((C+130:ℕ):ℝ)) ha' hA' Ω Ωmat.adjugate hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut) →
    ChosenOrbitSequenceAt row col r f a p x seq)
    [Nonempty I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (r : ℕ)
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (hb : 0 < b) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r)  (c C : ℕ) (A₀ cM α₁ : ℝ) (ha : 0 < α₁) 
    (hA : 0 ≤ A₀)  (p : ℕ) [Fact p.Prime]
      
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {A : AbelianVariety L} {E : VectorExtension A}
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {coef : L}
    (D : WeierstrassCurve.Affine ℤ)
    (data : MarkedArchClassical E e s coef (algebraMap ℚ L ((D.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hΩmat : (twistPeriods data.Λ data.quasi).det = twistTau)
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (mult : ℕ) (hm : 2 ≤ mult) (hp : 1 ≤ p₁) (s₀ : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (x : MarkParam I (PairIndex I) → ℚ_[p])
    {K : Type} [Field K] [Algebra L K]
    : ∀ (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (hI : ∃ y : L, y^2 = -1)
    (size : letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
            ∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
              Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^(2*r*(labelExponent I+2)+1))
    (Ccut : ℝ) (hcut₀ : 1 ≤ Ccut) (z t : I → ℂ) (gamma : (PairIndex I) → ℂ)
    (chart : EllipticChart (Labels (upperMarks (I:=I))))
    (coeff : (Fin (2*r) → Col I (PairIndex I)) → ℚ) (hne : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ coeff (markedSample r (twistPeriods data.Λ data.quasi).adjugate z) =
      (twistPeriods data.Λ data.quasi).adjugate.det ^ r * aeval z f)
    (q : ℕ → ℕ),
    let Ωmat := twistPeriods data.Λ data.quasi
    let hΩ : Ωmat.adjugate.det ≠ 0 := (twist_det _ hΩmat).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame Ωmat.adjugate hΩ
    let bb := twistLiftColumns (fun i => mult • z i) (fun i => mult • t i)
    let centralGamma := mult • gamma
    let ε₀ := 1 / ((mult : ℤ) : ℂ)
    let eF := 2*r*(labelExponent I+2)+1
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    let periods := data.periods
    let curve := chosenTowerChart (J:=K₀) E e s coef (algebraMap ℚ L ((D.c₄ : ℚ)/12)) data hζ
    let hpos : 0 < mult := lt_of_lt_of_le (by decide : 0 < (2:ℕ)) hm
    let hU := (rankStopActualPeriod data hΩmat).1
    let hdet := (rankStopActualPeriod data hΩmat).2.1
    let ha₀ := (rankStopActualPeriod data hΩmat).2.2.1
    let hb₀ := (rankStopActualPeriod data hΩmat).2.2.2
    let simple := (rankStopActualChart (J:=K₀) data hζ).1
    let zeros := (rankStopActualChart (J:=K₀) data hζ).2
    let row := fun p : (PairIndex I) => p.val.1
    let col := fun p : (PairIndex I) => p.val.2
    let w := markNormalized (fun p : PairIndex I => p.val.1) (fun p => p.val.2) 1 1 Ωmat.adjugate
      (fun i => (twistV Ωmat bb i 0, twistV Ωmat bb i 1)) (-centralGamma + 0) 0 0
    let nword := Fintype.card (MarkWord I (PairIndex I) (2*r))
    let lvl := fun t => stageSize nword (level b nword t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError nword (level b nword t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError nword (level b nword t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    RankStopStable row col ε₀ r w (cutoff b) j (level b nword) →
    (∀ᶠ t in atTop, markStopped r nword w (cutoff b t) (level b nword t) (j t)) →
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
        (forms t) (pool t) p (2*r) (lvl t) (q t)) →

    ∀ (nz : ∀ t, NeZero (seq t ^ (2*r))) (hq : ∀ t, q t ∣ seq t ^ (2*r))
      (hdpool : ∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)),
    let cA : ℝ := ((C+146:ℕ):ℝ)
    let hca : ((C+131:ℕ):ℝ) ≤ cA := by unfold cA; exact_mod_cast (show C+131 ≤ C+146 by omega)
    let d := Fintype.card (Col I (PairIndex I))
    let ix := (Fintype.equivFin (Col I (PairIndex I))).symm
    let hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
    let hex : 0 < exponent d (2*r) := by unfold exponent; positivity
    let hc₀ : 0 < gridDenominator row col r f a := (fixed_grid_denominator row col r f a).choose_spec.1
    let ha' : 43 ≤ ((C+130:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) C)]
    let hA' : ((C+130:ℕ):ℝ)+1 ≤ cA := by push_cast at hca ⊢; linarith

    let budget := cA+2
    let Emin := cA+4
    let e := (modeColumns I).trans ix.symm
    let P₀ := fullPeriods ix.symm Ωmat bb centralGamma
    let s := columnFlip ∘ ix
    (∀ (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
      (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
      (power : ℕ) (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
      (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
      (V : Matrix (Fin d) (Fin d) ℂ),
      (∀ i, V * M i = 1) →
      (∀ i, M i = jetSymbol (algebraicMatrix e (fun i j => chart.ζ (chart.q i j)) chart.q P₀ s)) →
      (∀ᶠ i in atTop,
      let m := seq i
      letI := nz i
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let τ := (τK.comp (fields i).val).restrictScalars ℚ
      let h := fun v : Fin (2*r) → Fin d => τ (pureCoordinates (2*r)
        (Q484.HeightGrid.direction I (PairIndex I) F) (ix ∘ v))
      (sub i).index = m ∧
      (∀ [Fintype (sub i)], sampledBounds (globalFullTransform (fun _ : Fin (2*r) => M i) h)
        m (2*r) (m^(2*r)) (sub i)) ∧
      chosenStageModelData ix row col r f a 5 Ω Ωmat.adjugate hΩ hU power m (sub i)
        (Q484.Scales.degree b i (j i) : ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) ∧
      1 ≤ (m:ℝ) ∧ (∀ x y, ‖M i x y‖ ≤ (m:ℝ)) ∧ (∀ x y, ‖V x y‖ ≤ (m:ℝ)) ∧
      actualLeftData ix chart e P₀ s (M i) m (sub i)) →
    ∀ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E → ∀ hv : 154 ≤ v₀,
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) → C₁ ≤ z → 6*z+1 ≤ E →
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) →
    rankStopMassData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ (A:=((C+130:ℕ):ℝ)) ha' hA' Ω Ωmat.adjugate hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) mult hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut) →
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro τK fields fin normal baseAlg hI size Ccut hcut₀ z t gamma chart coeff hne read q
  intro Ωmat hΩ Ω bb centralGamma ε₀ eF Wbase periods curve hpos hU hdet ha₀ hb₀ simple zeros
  intro row col w nword lvl forms pool growth prev stable stop sample nz hq hdpool
  intro cA hca d ix hd hex hc₀ ha' hA' budget Emin eqv P₀ flip supply
  refine hI.elim fun y hy => ?_
  refine (rankStopWaveI y hy).elim fun imag himag => ?_
  refine (rankStopActualFlow D).elim fun W got => ?_
  refine got.elim fun T₁ laws => ?_
  have hw₀ := laws.1
  have hflow := laws.2.1
  exact run r f a b j seq hb scale hr c C eF A₀ cM α₁ ha hA p Ω Ωmat hΩ hU
    p₁ u₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) mult hpos hdet periods ha₀ hb₀
    curve simple zeros hp s₀ place L x τK fields imag himag size Ccut hcut₀ hΩmat bb centralGamma 0 chart ε₀
    coeff hne read q p scale.m_top growth prev stable stop sample nz hq hdpool (supply W T₁ hw₀ hflow)
#print axioms rankStopActualWaveStable
end Q484.CompareFull.Split
