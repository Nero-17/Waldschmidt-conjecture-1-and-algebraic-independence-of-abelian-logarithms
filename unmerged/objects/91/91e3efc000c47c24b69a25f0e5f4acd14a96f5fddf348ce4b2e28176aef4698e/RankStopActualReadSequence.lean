import Q484.HeightFull.RankStopActualRead
import Q484.HeightFull.RankStopActualSupply
import Q484.HeightFull.RankStopWaveChoice
import Q484.HeightFull.ChosenSampledOrbit
import Q484.HeightFull.ChosenStageLetterBudget
import Q484.HeightFull.ChosenMovingCoeff
import Q484.HeightFull.ChosenStageJoint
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
theorem rankStopActualReadSequence [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (BF A₀ cA cM α₁ : ℝ) (ha : 0 < α₁) (hex : 0 < exponent d (2*r))
    (hA : 0 ≤ A₀) (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) {A : ℝ} (ha' : 43 ≤ A) (hA' : A+1 ≤ cA) 
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (p₁ u₀ v₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (hv : 154 ≤ v₀) (s₀ : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (hca : ((C+131:ℕ):ℝ) ≤ cA) (hb : cA+2 ≤ budget) (he : cA+4 ≤ E)
    (recv : rankStopActualRead row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF BF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x)
    (supply : rankStopActualSupply row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF BF A₀ cA cM α₁ ha hex hA ix p hc₀ ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x) :
    ChosenOrbitSequenceAt row col r f a p x seq := by
  refine rankStopWaveSequence row col r f a scale hr hd hex (eF+1) C 1 cM cA E budget α₁ ha
    hca hb he place (L:=L) x ?_
  unfold rankStopActualSupply at supply
  unfold rankStopActualRead at recv
  refine Filter.Eventually.mono (recv.and supply) ?_
  intro i hpair
  refine hpair.2 (ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x (seq i) (Q484.Scales.degree b i (j i)) (2*(gridZ (seq i))⁻¹)) ?_
  exact @hpair.1 Base _ _ place _ _ _ L _ _ _ E₀ _ _ x
#print axioms rankStopActualReadSequence
end Q484.CompareFull.Split
