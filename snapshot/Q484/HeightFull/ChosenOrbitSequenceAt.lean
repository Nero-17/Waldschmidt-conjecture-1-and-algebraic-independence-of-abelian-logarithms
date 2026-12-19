import Q484.HeightFull.ChosenOrbitDataAt
import Q484.HeightFull.ChosenOrbitSequence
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
inductive ChosenOrbitSequenceAt (p : ℕ) [Fact p.Prime] {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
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
    (data : ∀ᶠ i in atTop, ChosenOrbitDataAt row col r f a k d₀ eF eD BF cW cM cA E b α₁
      p place L x (seq i) (Δ i) (initial i))

theorem ChosenOrbitData.toAt
    {k d₀ eF eD : ℕ} {BF cW cM cA E b α₁ : ℝ}
    {Base : Type} [Field Base] [NumberField Base]
    {p : ℕ} [Fact p.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {x : MarkParam I J → ℚ_[p]} {m Δ : ℕ} {initial : ℝ}
    (h : ChosenOrbitData row col r f a k d₀ eF eD BF cW cM cA E b α₁ p place L x m Δ initial) :
    ChosenOrbitDataAt row col r f a k d₀ eF eD BF cW cM cA E b α₁ p place L x m Δ initial := by
  cases h with
  | @mk F _ _ _ _ _ _ _ _ event W₀ R prec o d hfield hdGrid letters n deg len hdeg den hlen
      degBound hl hletters hden M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi _ fw
      hdenCost hn₁ hl₁₀ Γ plane hwidth size _ _ _ power heightLoss loss Cside C₁ z S hτ
      register models hsu hrank hradius hlen₀ =>
    exact ChosenOrbitDataAt.mk o d hfield hdGrid
      (fun v => algebraMap ℚ_[p] (receiveField F p place v)) letters hdeg hlen degBound
      hl hletters hden M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi fw hdenCost
      hn₁ hl₁₀ plane hwidth size power heightLoss loss Cside C₁ z S hτ register models
      hsu hrank hradius hlen₀

theorem ChosenOrbitSequence.toAt {p : ℕ} [Fact p.Prime] {x : MarkParam I J → ℚ_[p]}
    {seq : ℕ → ℕ} (h : ChosenOrbitSequence row col r f a p x seq) :
    ChosenOrbitSequenceAt row col r f a p x seq := by
  cases h with
  | mk scale hk hd hp initial hi eF eD BF cW cM ha he hb cA E hbA hcE hwE place hα₁ data =>
    exact ChosenOrbitSequenceAt.mk scale hk hd hp initial hi eF eD BF cW cM ha he hb cA E
      hbA hcE hwE place hα₁ (data.mono fun _ h => h.toAt row col r f a)

#print axioms ChosenOrbitData.toAt
#print axioms ChosenOrbitSequence.toAt
end
end Q484.HeightGrid.Direct