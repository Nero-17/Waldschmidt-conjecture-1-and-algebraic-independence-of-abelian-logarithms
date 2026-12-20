import Q484.HeightFull.RankStopSampleSupply
import Q484.HeightFull.RankStopSampleSequence
import Q484.HeightFull.RankStopWaveChoice
import Q484.HeightFull.ChosenSampledOrbit
import Q484.HeightFull.RankStopStageWave
import Q484.HeightFull.ChosenSampledWave
import Q484.HeightFull.ChosenWaveField
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
open Q484.HeightGrid.Direct Q484.Signed.Direct Q484.ReceivingFull Q484.Signed Q484.Division IsDedekindDomain NumberField Q484.Upper Q484.HeightFull
set_option backward.isDefEq.respectTransparency true
open Q484.PositiveSection
theorem rankStopSamplePicked {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power u₀ : ℕ) (hb : 0 < b) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < exponent d (2*r))
    (c C eF : ℕ) (BF A₀ cM α₁ : ℝ) (ha : 0 < α₁)
    {c₀ : ℕ} (hc : 0 < c₀) (hA : 0 ≤ A₀)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    :
    let cA := ((C+131:ℕ):ℝ)
    let budget := cA+2
    let Emin := cA+4
    (    ∀ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E → 154 ≤ v₀ →
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) → C₁ ≤ z → 6*z+1 ≤ E →
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) →
    rankStopSampleSupply row col r f a b j seq d power C₁ E Cside scale hr hd hp c C eF BF A₀ cM α₁ ha hc hA p place L x) →
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro cA budget Emin supply
  obtain ⟨C₁,z,E,v₀,Cside,hE,hv,hs,hc₁,ht,hz,he,hm,run⟩ :=
    rankStopWavePrices row col r f a hb j seq power scale hr hd hp budget Emin u₀
  exact rankStopSampleSequence row col r f a b j seq d power C₁ E Cside scale hr hd hp
    c C eF BF A₀ cM α₁ ha hc hA p place L x hE run
    (supply C₁ z E v₀ Cside hE hv hs hc₁ ht hz he hm)
#print axioms rankStopSamplePicked
end Q484.CompareFull.Split
