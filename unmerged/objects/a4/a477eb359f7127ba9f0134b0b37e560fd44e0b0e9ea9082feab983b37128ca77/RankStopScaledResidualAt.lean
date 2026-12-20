import Q484.HeightFull.RankStopScaledResidual
import Q484.HeightFull.ReceivingBatchAtIncl
import Q484.SignedFull.DirectChosenOrbitPreciseAt
import Q484.HeightFull.ChosenOrbitDataAt
import Q484.HeightFull.ChosenResidualFinish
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
open Q484.Main Q484.Stopping Q484.HeightGrid
theorem rankStopScaledResidualAt [Nonempty (MarkParam I J)] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD : ℕ) (BF cW cM : ℝ) {α b : ℝ} (ha : 0 < α)
    (he : α/2 ≤ 2*exponent d₀ k) (hb : 0 ≤ b) (cA E : ℝ) (hbA : cA+2 ≤ b)
    (hcE : cA+1 ≤ E) (hwE : max cW 0 + 4 ≤ E)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] {α₁ : ℝ} (hα₁ : α < α₁)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (ε : ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ) (hu : Ω.adjugate.det ≠ 0)
    (hfa : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (Φ : MarkPower I J r →L[ℂ] ℂ)
    (read : ∀ z, Φ (markedSample r Ω.adjugate z) = Ω.adjugate.det ^ r * aeval z f)
    (b₀ : ℕ) (j : ℕ → ℕ)
    (data : ∀ᶠ i in atTop, ChosenOrbitDataAt row col r f a k d₀ eF eD BF cW cM cA E b α₁
      p place L x (seq i) (Δ i) (initial i)) :
    let d := Fintype.card (MarkWord I J (2*r))
    let w := twistStoppedVector row col ε Ω B γ 0
    let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
    let size := fun l => stageSize d (level b₀ d l) (j l)
    Tendsto size atTop atTop →
    (∀ᶠ l in atTop, ∀ i < j l, cutoff b₀ l i ≤ ((2^((size l)^4) : ℕ) : ℤ) ∧
        stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(size l)^5))⁻¹) →
    RankStopStable row col ε r w (cutoff b₀) j (level b₀ d) →
    (∀ᶠ l in atTop, size l ≤ seq l ∧ seq l ≤ 2*size l) →
    ∀ᶠ i in atTop, ∃ t b' : ℕ, t ≤ seq i ^ 1 ∧ b' ≤ seq i ^ eD ∧
      (aeval (projectMarks x) f = 0 →
        Nonempty (TraceData (aeval (projectMarks x) f) (W i) Φ
          (fun _ : Option (MarkParam I J → Fin (t*b'+1)) => 1)
          (fun i => aeval (projectMarks (fullPoint a i)) f)
          (gridTensor row col r Ω.adjugate f a) none (((2:ℝ)^((seq i)^4))⁻¹))) := by
  intro dim w W size growth prev stable bounds
  let v := fun i => (twistV Ω B i 0, twistV Ω B i 1)
  have hn : (1:ℂ) ≠ 0 := one_ne_zero
  let threshold := stageCutoff r row col ε 1 Ω.adjugate v (-γ + 0) hn hu f a Φ hfa read (eD+2)
  filter_upwards [chosen_orbit_precise_scale_at row col r f a scale hk hd hpositive initial hinitial
    eF eD (eD+2) BF cW cM ha he hb cA E hbA hcE hwE p place hα₁ Ω.adjugate (L:=L),
    data,growth.eventually (eventually_ge_atTop threshold),prev,stable,bounds,chosenResidualSize scale k eD] with i recv hdata ht hp hs hbounds sz₀
  cases hdata with
  | @mk F _ _ _ _ _ _ _ _ event W₀ R prec o d hfield hdGrid incl letters n deg len hdeg den hlen degBound hl hletters hden
      M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi _ fw hdenCost hn₁ hl₁₀ Γ plane hwidth sz
      _ _ _ power heightLoss loss Cside C₁ z S hτ register models hsu hrank hradius hlen₀ =>
    have hLen := sz₀.2 d hdGrid
    refine ⟨(auxU k (seq i))^100,d,by simpa using sz₀.1,hdGrid,fun hz => ?_⟩
    refine ReceivingBatchAt.receiving_batch_trace_incl row col r f a p (F:=F) place Ω.adjugate (W i) Φ
      _ _ _ x incl hfa ?_ hz

    exact recv (F:=F) (den:=den) o (fun v => incl v ∘ x) d hfield hdGrid letters hLen hdeg hlen degBound hl hletters hden
      M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi fw hfa (W i) Φ read ε 1 hn v (-γ + 0) hu
      (size i) (j i) (cutoff b₀ i) (stageError dim (level b₀ dim i)) ht hbounds.1 hbounds.2 hp rfl hs
      hdenCost hn₁ hl₁₀ plane hwidth sz power heightLoss loss Cside C₁ z S hτ register models hsu hrank hradius hlen₀

#print axioms rankStopScaledResidualAt
end
end Q484.HeightGrid.Direct

