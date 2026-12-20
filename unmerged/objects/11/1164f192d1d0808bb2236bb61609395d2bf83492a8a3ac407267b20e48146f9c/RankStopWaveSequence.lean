import Q484.HeightFull.ChosenOrbitSequenceAt
import Q484.HeightFull.ChosenRankedWave
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 12500000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
open Q484.Signed.Direct
open Q484.ReceivingFull
set_option backward.isDefEq.respectTransparency true
theorem rankStopWaveSequence {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {d : ℕ} (hr : 0 < r) (hd : 0 < d) (hp : 0 < exponent d (2*r))
    (eF C : ℕ) (BF cM cA E budget α₁ : ℝ) (hα : 0 < α₁)
    (ha : ((C+131:ℕ):ℝ) ≤ cA) (hb : cA+2 ≤ budget) (hE : cA+4 ≤ E)
    {Base : Type} [Field Base] [NumberField Base]
    {p : ℕ} [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal]
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (data : ∀ᶠ i in atTop, ChosenOrbitDataAt row col r f a (2*r) d eF 3 BF ((C+131:ℕ):ℝ) cM cA E budget α₁
      p place L x (seq i) (Δ i) (2*(gridZ (seq i))⁻¹)) :
    ChosenOrbitSequenceAt row col r f a p x seq := by
  have hn : 0 ≤ ((C+131:ℕ):ℝ) := Nat.cast_nonneg _
  refine .mk scale (k:=2*r) (by omega) hd hp _ (doubleInitialGrid scale.m_top (2*r)) eF 3
    BF ((C+131:ℕ):ℝ) cM (α:=min (α₁/2) (2*exponent d (2*r))) (b:=budget) ?_ ?_ (by linarith)
    cA E hb (by linarith) ?_ place (α₁:=α₁) ?_ (L:=L) data
  · exact lt_min (by positivity) (by positivity)
  · have h := min_le_right (α₁/2) (2*exponent d (2*r))
    linarith
  · rw [max_eq_left hn]
    linarith
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

#print axioms rankStopWaveSequence
end
end Q484.HeightGrid.Direct
