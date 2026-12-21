import Q484.HeightFull.ChosenOrbitData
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
inductive ChosenOrbitSequence (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (seq : ℕ → ℕ) : Prop where
  | mk {Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD : ℕ) (BF cW cM : ℝ) {α b : ℝ} (ha : 0 < α)
    (he : α/2 ≤ 2*exponent d₀ k) (hb : 0 ≤ b) (cA E : ℝ) (hbA : cA+2 ≤ b)
    (hcE : cA+1 ≤ E) (hwE : max cW 0 + 4 ≤ E)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] {α₁ : ℝ} (hα₁ : α < α₁)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (data : ∀ᶠ i in atTop, ChosenOrbitData row col r f a k d₀ eF eD BF cW cM cA E b α₁
      p place L x (seq i) (Δ i) (initial i))

end
end Q484.HeightGrid.Direct

