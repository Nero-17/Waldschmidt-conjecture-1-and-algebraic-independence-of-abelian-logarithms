import Q484.HeightFull.ChosenOrbitSequence
import Q484.HeightFull.ChosenStage
import Q484.HeightFull.ChosenOrbitAtField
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
open Q484.Main Q484.Stopping
theorem chosenOrbitLinked (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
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
    (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, Algebra Base (F i)]
    [∀ i, Algebra L (F i)] [∀ i, FiniteDimensional L (F i)] [∀ i, IsScalarTower ℚ L (F i)]
    [∀ i, IsGalois L (F i)] [∀ i, Fintype (F i ≃ₐ[L] F i)]
    (w : Col I J → ℂ) (b₀ : ℕ) (j : ℕ → ℕ)
    (model : ℕ → Prop)
    (stable : (∀ᶠ i in atTop, model i) →
      MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ (Fintype.card (MarkWord I J (2*r)))))
    (joint : ∀ᶠ i in atTop, model i ∧
      ChosenOrbitAtField row col r f a k d₀ eF eD BF cW cM cA E b α₁
        p place L x (seq i) (Δ i) (initial i) (F i)) :
    MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ (Fintype.card (MarkWord I J (2*r)))) ∧
      ChosenOrbitSequence row col r f a p x seq := by
  refine ⟨stable (joint.mono fun _ h => h.1), .mk scale hk hd hpositive initial hinitial eF eD
    BF cW cM ha he hb cA E hbA hcE hwE place hα₁ (L:=L) ?_⟩
  filter_upwards [joint] with i hi
  exact ChosenOrbitAtField.toData row col r f a k d₀ eF eD BF cW cM cA E b α₁ p place L x
    (seq i) (Δ i) (initial i) hi.2

#print axioms chosenOrbitLinked
end
end Q484.HeightGrid.Direct

