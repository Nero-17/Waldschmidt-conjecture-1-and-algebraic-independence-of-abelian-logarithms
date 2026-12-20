import Q484.HeightFull.RankStopStageWave
import Q484.HeightFull.RankStopWaveSequence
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
theorem rankStopWaveChoice {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {b : ℕ} (hb : 0 < b) (j seq : ℕ → ℕ) (power : ℕ)
    (scale : PaperScale seq (fun t => Q484.Scales.degree b t (j t)))
    (hr : 0 < r) (hdim : 0 < d) (hexponent : 0 < exponent d (2*r)) (C u₀ : ℕ) :
    let cA := ((C+131:ℕ):ℝ)
    let budget := cA+2
    let Emin := cA+4
    ∃ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E ∧ 154 ≤ v₀ ∧
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside ∧ ((u₀+50:ℕ):ℝ) ≤ C₁ ∧
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) ∧ C₁ ≤ z ∧ 6*z+1 ≤ E ∧
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) ∧
    rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside ∧
    ∀ (eF : ℕ) (BF cM α₁ : ℝ) (_ : 0 < α₁)
    {Base : Type} [Field Base] [NumberField Base]
    {p : ℕ} [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal]
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (data : ∀ᶠ i in atTop, ChosenOrbitDataAt row col r f a (2*r) d eF 3 BF ((C+131:ℕ):ℝ) cM cA E budget α₁
      p place L x (seq i) (Q484.Scales.degree b i (j i)) (2*(gridZ (seq i))⁻¹)),
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro cA budget Emin
  obtain ⟨C₁,z,E,v₀,Cside,hE,hv,hs,hc,ht,hz,he,hp,run⟩ :=
    rankStopWavePrices row col r f a hb j seq power scale hr hdim hexponent budget Emin u₀
  refine ⟨C₁,z,E,v₀,Cside,hE,hv,hs,hc,ht,hz,he,hp,run,?_⟩
  intro eF BF cM α₁ hα Base _ _ p _ place _ _ _ L _ _ _ E₀ _ _ x data
  exact rankStopWaveSequence row col r f a scale hr hdim hexponent eF C BF cM cA E budget α₁ hα
    le_rfl le_rfl hE place (L:=L) x data
#print axioms rankStopWaveChoice
end Q484.CompareFull.Split
