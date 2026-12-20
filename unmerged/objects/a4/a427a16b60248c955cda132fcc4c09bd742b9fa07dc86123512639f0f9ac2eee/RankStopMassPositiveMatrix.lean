import Q484.HeightFull.RankStopMassSequence
import Q484.HeightFull.RankStopWaveChoice
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
open Q484.HeightGrid.Direct Q484.ReceivingFull Q484.PositiveSection
theorem rankStopMassPositiveMatrix (givenOrbit : positiveOrbitStatement) [Nonempty I]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (power : ℕ) (hb : 0 < b) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r)  (c C eF : ℕ) (A₀ cM α₁ : ℝ) (ha : 0 < α₁) 
    (hA : 0 ≤ A₀)  (p : ℕ) [Fact p.Prime]
      
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (s₀ : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    {K : Type} [Field K] [Algebra L K]
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    [baseAlg : ∀ t, Algebra Base (fields t)]
    (imag : L) (himag : algebraMap L ℂ imag = Complex.I)
    (size : letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
            ∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
              Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^eF)
    (Ccut : ℝ) (hcut₀ : 1 ≤ Ccut)
    :
    let cA : ℝ := ((C+146:ℕ):ℝ)
    let hca : ((C+131:ℕ):ℝ) ≤ cA := by unfold cA; exact_mod_cast (show C+131 ≤ C+146 by omega)
    let d := Fintype.card (Col I J)
    let ix := (Fintype.equivFin (Col I J)).symm
    let hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
    let hex : 0 < exponent d (2*r) := by unfold exponent; positivity
    let hc₀ : 0 < gridDenominator row col r f a := (fixed_grid_denominator row col r f a).choose_spec.1
    let ha' : 43 ≤ ((C+130:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) C)]
    let hA' : ((C+130:ℕ):ℝ)+1 ≤ cA := by push_cast at hca ⊢; linarith

    let budget := cA+2
    let Emin := cA+4
    ∀     (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
    (matrix :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)

    let F := ↥(fields i)
    letI : NumberField F := towerNumberField L (fields i)
    letI : IsGalois L F := towerGalois L (fields i)
    letI : Fintype (F ≃ₐ[L] F) := Fintype.ofFinite _
    let τ := (τK.comp (fields i).val).restrictScalars ℚ
    ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)],

    let k := 2*r
    let N := m^k
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ)*smoothR m^20⌉₊
    let G := Multiplicative (Fin d → ZMod N)
    let M₀ := M i
    let S := sub i
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    let U₀ := fun _ : Fin k => M₀
    S.index = m ∧ (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) ∧
    chosenStageModelData ix row col r f a 5 Ω U hΩ hU power m S (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) ),
    (∀ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E → ∀ hv : 154 ≤ v₀,
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) → C₁ ≤ z → 6*z+1 ≤ E →
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) →
    rankStopMassData row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ (A:=((C+130:ℕ):ℝ)) ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub Ccut) →
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro cA hca d ix hd hex hc₀ ha' hA' budget Emin M sub matrix data
  obtain ⟨C₁,z,E,v₀,Cside,hE,hv,hs,hc₁,ht,hz,he,hm,run⟩ :=
    rankStopWavePrices row col r f a hb j seq power scale hr hd hex budget Emin u₀
  have hcA : ((C+130:ℕ):ℝ)+16 ≤ cA := by unfold cA; push_cast; linarith
  exact rankStopMassSequence givenOrbit row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF A₀ cA cM α₁ ha hex hA ix p hc₀ (A:=((C+130:ℕ):ℝ)) ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x τK fields M sub matrix imag himag size Ccut hcut₀ hcA hca hs hc₁ ht le_rfl hE run
    (data C₁ z E v₀ Cside hE hv hs hc₁ ht hz he hm)
#print axioms rankStopMassPositiveMatrix
end Q484.CompareFull.Split

