import Q484.HeightFull.RankStopActualLeft
import Q484.HeightFull.RankStopActualField
namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection Filter
open Q484.Main Q484.Stopping Q484.General Q484.OneEquation Q484.MovingCompare Q484.QuantTheta
open Q484.Readout Q484.FourierCut Q484.Compression Q484.Corners
open scoped Classical Matrix
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.Division Q484.HeightFull MvPolynomial Filter Topology Q484.HeightGrid Q484.Criterion

set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance samplePaidLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.CompareFull.Split Q484.NodeVary Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper Q484.Tensor Q484.Spectral
theorem rankStopPaidLeft {d : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Nonempty (MarkParam I (PairIndex I))]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (bb : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (u : ℂ)
    (E₀ : EllipticChart (Labels (upperMarks (I:=I))))

    (ε₀ : ℂ) (r : ℕ)
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    (Ω₀ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : Ω.adjugate.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, Ω.adjugate *ᵥ periodPair v = periodPair (Ω.adjugate.det • Ω₀.symm v)) (hr : 0 < r)
    (c : (Fin (2*r) → Col I (PairIndex I)) → ℚ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (markedSample r Ω.adjugate z) = Ω.adjugate.det ^ r * aeval z f)
    {b : ℕ} (hb : 0 < b)
    (j seq q : ℕ → ℕ) (prime : ℕ) (grow : Tendsto seq atTop atTop)
    {L K : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field K] [Algebra L K] :
    let e := (modeColumns I).trans idx.symm
    let P₀ := fullPeriods idx.symm Ω bb γ
    let s := columnFlip ∘ idx
    let w := markNormalized (fun p : PairIndex I => p.val.1) (fun p => p.val.2) 1 1 Ω.adjugate
      (fun i => (twistV Ω bb i 0, twistV Ω bb i 1)) (-γ + 0) 0 0
    let Mbase := jetSymbol (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
    let row := fun p : PairIndex I => p.val.1
    let col := fun p : PairIndex I => p.val.2
    let n := Fintype.card (MarkWord I (PairIndex I) (2*r))
    let lvl := fun t => stageSize n (level b n t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError n (level b n t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError n (level b n t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    RankStopStable row col ε₀ r w (cutoff b) j (level b n) →
    (∀ᶠ t in atTop, markStopped r n w (cutoff b t) (level b n t) (j t)) →
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t)) →

    ∀ (nz : ∀ t, NeZero (seq t ^ (2*r))) (hq : ∀ t, q t ∣ seq t ^ (2*r))
      (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)),
    letI := nz
    letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
    ∀ (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
      [fin : ∀ t, FiniteDimensional L (fields t)],
    ∃ (power : ℕ) (M₀ : ℕ → Matrix (Fin d) (Fin d) ℂ)
      (S : ∀ i, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
      (V : Matrix (Fin d) (Fin d) ℂ),
      (∀ i, V * M₀ i = 1) ∧ (∀ i, M₀ i = Mbase) ∧ ∀ᶠ i in atTop,
      let m := seq i
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let τ := (τK.comp (fields i).val).restrictScalars ℚ
      let h := fun v : Fin (2*r) → Fin d => τ (pureCoordinates (2*r)
        (Q484.HeightGrid.direction I (PairIndex I) F) (idx ∘ v))
      (S i).index = m ∧
      (∀ [Fintype (S i)], sampledBounds (globalFullTransform (fun _ : Fin (2*r) => M₀ i) h)
        m (2*r) (m^(2*r)) (S i)) ∧
      chosenStageModelData idx row col r f a 5 Ω₀ Ω.adjugate hτ hU power m (S i)
        (Q484.Scales.degree b i (j i) : ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) ∧
      1 ≤ (m:ℝ) ∧ (∀ x y, ‖M₀ i x y‖ ≤ (m:ℝ)) ∧ (∀ x y, ‖V x y‖ ≤ (m:ℝ)) ∧
      actualLeftData idx E₀ e P₀ s (M₀ i) m (S i) := by
  intro e P₀ s w Mbase row col n lvl forms pool growth prev stable stop sample nz hq hd
  letI : ∀ t, NeZero (seq t ^ (2*r)) := nz
  letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
  intro τK fields fin
  obtain ⟨power,V,B,_,inv,ev⟩ := rankStopActualLeft idx Ω hΩ bb γ u E₀ ε₀ r f a 5 Ω₀ hτ hU hr
    c ha read hb j seq q prime grow growth prev stable stop sample nz hq hd
  let ix := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) idx
  let S := fun t => (samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I)))
    (pool t) (hq t) (hd t) (B t)).map (permute ix ((seq t)^(2*r))).toAddMonoidHom
  refine ⟨power,fun _ => Mbase,S,V,fun _ => inv,fun _ => rfl,?_⟩
  filter_upwards [ev] with i hi
  let F := ↥(fields i)
  letI : NumberField F := towerNumberField L (fields i)
  let τ := (τK.comp (fields i).val).restrictScalars ℚ
  have left := hi.2.2.2.2
  have bounds := left F τ.toRingHom
  exact ⟨bounds.1,bounds.2.1,hi⟩

#print axioms rankStopPaidLeft
end Q484.Height.ComplexFactor


