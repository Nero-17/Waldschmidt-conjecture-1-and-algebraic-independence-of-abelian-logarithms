import Q484.HeightFull.RankStopSampleLeft
import Q484.HeightFull.RankStopStageData
namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection Filter
open Q484.Main Q484.Stopping Q484.General Q484.OneEquation Q484.MovingCompare Q484.QuantTheta
open Q484.Readout Q484.FourierCut Q484.Compression Q484.Corners
open scoped Classical Matrix
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology Q484.HeightGrid Q484.Criterion

set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance sampleActualLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.CompareFull.Split Q484.NodeVary Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper Q484.Tensor Q484.Spectral
theorem rankStopActualLeft {d : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Nonempty (MarkParam I (PairIndex I))]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (bb : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (u : ℂ)
    (E₀ : EllipticChart (Labels (upperMarks (I:=I))))

    (ε₀ : ℂ) (r : ℕ)
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ) (depth : ℕ)
    (Ω₀ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : Ω.adjugate.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, Ω.adjugate *ᵥ periodPair v = periodPair (Ω.adjugate.det • Ω₀.symm v)) (hr : 0 < r)
    (c : (Fin (2*r) → Col I (PairIndex I)) → ℚ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (markedSample r Ω.adjugate z) = Ω.adjugate.det ^ r * aeval z f)
    {b : ℕ} (hb : 0 < b)
    (j seq q : ℕ → ℕ) (prime : ℕ) (grow : Tendsto seq atTop atTop) :
    let e := (modeColumns I).trans idx.symm
    let P₀ := fullPeriods idx.symm Ω bb γ
    let s := columnFlip ∘ idx
    let w := markNormalized (fun p : PairIndex I => p.val.1) (fun p => p.val.2) 1 1 Ω.adjugate
      (fun i => (twistV Ω bb i 0, twistV Ω bb i 1)) (-γ + 0) 0 0
    let M₀ := jetSymbol (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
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
    ∃ (power : ℕ) (V : Matrix (Fin d) (Fin d) ℂ) (B : ∀ t, ∀ l : ↥(pool t), Submodule (ZMod l.val) (MarkWord I (PairIndex I) (2*r) → ZMod l.val)),
      (∀ t, ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val (forms t)) (B t l)) ∧
      V * M₀ = 1 ∧ ∀ᶠ t in atTop,

        let ix := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) idx
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pool t) (hq t) (hd t) (B t)
        let S' := S.map (permute ix ((seq t)^(2*r))).toAddMonoidHom
        chosenStageModelData idx row col r f a depth Ω₀ Ω.adjugate hτ hU power (seq t) S'
          (Q484.Scales.degree b t (j t) : ℝ) ((2:ℝ)^Q484.Scales.count b t (j t)) ∧
      1 ≤ ((seq t):ℝ) ∧
      (∀ i j, ‖M₀ i j‖ ≤ ((seq t):ℝ)) ∧ (∀ i j, ‖V i j‖ ≤ ((seq t):ℝ)) ∧
      ∀ (E : Type) [Field E] (σ : E →+* ℂ),
        S'.index = (seq t) ∧ (∀ [Fintype S'], sampledBounds
          (globalFullTransform (fun _ : Fin (2*r) => M₀) (fun x => σ (pureCoordinates (2*r) (Q484.HeightGrid.direction I (PairIndex I) E) (idx ∘ x)))) (seq t) (2*r) ((seq t)^(2*r)) S') ∧
        ∀ {K β : Type} [Field K] [Algebra K E],



        ∀ (ζ : E) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod ((seq t)^(2*r))))
        (g₂ : K) (Y : ∀ i, (Labels (upperMarks (I:=I))) i → K) (h₂ : σ (algebraMap K E g₂) = E₀.g₂)
        (hY : ∀ i j, σ (algebraMap K E (Y i j)) = E₀.Y (E₀.q i j))
        (ok : (Multiplicative (Fin d → ZMod ((seq t)^(2*r)))) → Prop) (v : (Multiplicative (Fin d → ZMod ((seq t)^(2*r)))) → Values (F := E) (Labels (upperMarks (I:=I))))
        (q : BoundedFrequency d (seq t) → MvPolynomial (Unit × MarkedProjection.P (Labels (upperMarks (I:=I)))) K)
        (bad : Finset (Multiplicative (Fin d → ZMod ((seq t)^(2*r))))) (b₀ v₀ : ℕ) (hm : 1 ≤ (seq t)) (hr : 2^40 ≤ smoothR (seq t)) (hb : max 50 (40+v₀)+1 ≤ b₀)
        {ρ V : ℝ}
        (X₀ : Set (Fin d → ℂ))
        (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
          (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀),
        let Z := periodForms e P₀ s
        let M := fun _ : Fin (2*r) => M₀
        let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
        let point := fun x => MarkedProjection.point (ok x) (v x)
        let denom := MarkedProjection.denom (Labels (upperMarks (I:=I)))
        let b := Z.chart E₀
        (∀ x, ok x → GridValues σ (v x) Z E₀
          (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
        (0 < ρ) →
        (∀ j, AnalyticOnNhd ℂ (fun z => b z j) X₀) →
        (bad.card * ⌊smoothR (seq t)⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod ((seq t)^(2*r))))) →
        (∀ x ∉ bad, ok x) →
        (1 ≤ V) →
        (∀ r i, (jetOrder (seq t) : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
        (V ≤ (2:ℝ)^(smoothR (seq t) ^ v₀ : ℝ)) →
        (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (σ.comp (algebraMap K E)) (q u)) -
          Complex.exp (sourceModeLinear u x)‖ ≤ (1/2:ℝ)^⌈((seq t):ℝ)*smoothR (seq t)^b₀⌉₊) →
        let values := fun u y => jetAtPoint denom W q (point y) u
        let raw := fun u => productJet (jetOrder (seq t)) (values u)
        let deleted := Fintype.card (JetIndex d (jetOrder (seq t))) * (Fintype.card (Multiplicative (Fin d → ZMod ((seq t)^(2*r)))) / ⌊smoothR (seq t)⌋₊^40)
        (deleted:ℝ) ≤ 1*(smoothR (seq t)^30)⁻¹*Fintype.card ((JetIndex d (jetOrder (seq t)) × (Multiplicative (Fin d → ZMod ((seq t)^(2*r)))))) ∧
        ∀ (χ : (Multiplicative (Fin d → ZMod ((seq t)^(2*r)))) → (Multiplicative (Fin d → ZMod ((seq t)^(2*r)))) →* Eˣ), (∀ x y, (χ x y : E) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
          ∀ (rr : (Fin (2*r) × β)) (w : BoundedFrequency d (seq t)),
          ∃ L E : Matrix (JetIndex d (jetOrder (seq t)) × (Multiplicative (Fin d → ZMod ((seq t)^(2*r))))) (JetIndex d (jetOrder (seq t)) × (Multiplicative (Fin d → ZMod ((seq t)^(2*r))))) ℂ, (raw w).map σ =
            frequencyIdeal σ (fun _ => χ) divisionQ divisionQ_bijective
              (fun t => M t.1) (jetOrder (seq t)) rr w + L + E ∧
            L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-(((seq t):ℝ)*smoothR (seq t)^(50:ℝ))) := by
  intro e P₀ s w M₀ row col n lvl forms pool growth prev stable stop sample nz hq hd
  letI : ∀ t, NeZero (seq t ^ (2*r)) := nz
  letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
  have st := rankStopStageData ε₀ idx row col r f a depth Ω₀ Ω.adjugate hτ hU hr
    (fun i => (twistV Ω bb i 0, twistV Ω bb i 1)) (-γ + 0) c ha read hb j seq q prime
    growth prev stable stop sample nz hq hd
  let power := st.choose
  let B := st.choose_spec.choose
  have st₂ := st.choose_spec.choose_spec
  have compl := st₂.1
  have models := st₂.2
  have sl := rankStopSampleLeft (k:=2*r) idx Ω hΩ bb γ u E₀
  let V := sl.choose
  have hv := sl.choose_spec
  have ev := hv.2
  refine Exists.intro power ?_
  refine Exists.intro V ?_
  refine Exists.intro B ?_
  refine And.intro compl (And.intro hv.1 ?_)
  filter_upwards [models,grow.eventually ev,sample] with t model bounds sel
  refine ⟨model,bounds.1,bounds.2.1,bounds.2.2.1,?_⟩
  intro E _ σ
  exact bounds.2.2.2 sel (hq t) (hd t) (B t) (compl t) E σ

#print axioms rankStopActualLeft
end Q484.Height.ComplexFactor







