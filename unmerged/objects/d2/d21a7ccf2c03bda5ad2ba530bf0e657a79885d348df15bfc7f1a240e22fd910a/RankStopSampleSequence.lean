import Q484.HeightFull.RankStopSampleSupply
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
theorem rankStopSampleSequence {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (C₁ E Cside : ℝ) 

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
    cA+4 ≤ E →
    rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside →
    rankStopSampleSupply row col r f a b j seq d power C₁ E Cside scale hr hd hp c C eF BF A₀ cM α₁ ha hc hA p place L x →
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro cA budget hE run supply
  refine rankStopWaveSequence row col r f a scale hr hd hp (eF+1) C 1 cM cA E budget α₁ ha
    le_rfl le_rfl hE place (L:=L) x ?_
  unfold rankStopSampleSupply at supply
  refine Filter.Eventually.mono ((chosenSampledOrbit row col r f a b j seq d power budget C₁ E Cside run scale hr hd c C eF BF A₀ cA cM α₁ ha hc hA).and supply) ?_
  intro i hpair
  refine hpair.2 (ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x (seq i) (Q484.Scales.degree b i (j i)) (2*(gridZ (seq i))⁻¹)) ?_
  exact @hpair.1 Base _ _ p _ place _ _ _ L _ _ _ E₀ _ _ x
#print axioms rankStopSampleSequence
end Q484.CompareFull.Split
