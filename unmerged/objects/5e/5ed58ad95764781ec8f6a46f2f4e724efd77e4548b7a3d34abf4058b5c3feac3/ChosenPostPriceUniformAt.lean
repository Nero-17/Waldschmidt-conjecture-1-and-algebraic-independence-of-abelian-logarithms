import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.HeightFull.ChosenPostSeparatePriceAt

import Q484.SignedFull.RegisterMono
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)


set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8000 in
theorem chosen_receive_price_uniform_at (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : ∀ v, MarkParam I J → receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    (cut jetDegree q : ℕ)
    (A : Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) (sliceEndpoint h m₀ N₂ s₀) F)
    (mult : F) {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) (modulus : ℂ) (hmodulus : modulus ≠ 0) (hu₁ : U.det ≠ 0)
    (η : ℝ) (ht : 0 < t) (tolerance : ℝ)
    (res : matrixResidualAt (L := L) row col r f a p place x t d cut jetDegree q A mult U W Φ radius η tolerance gain rad br cr dr modulus hmodulus hu₁ P)
    (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance)
    (hbad : ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)))
    (hpaid : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {Γ : Type*} (plane : PlanarInput Γ)
    (u m : ℕ) (hu : 40 ≤ u) (huₜ : t = u^100) (hm' : 0 < m)
    (hq' : (m:ℝ) * (4 * (u:ℝ)^102) ≤ q)
    (hs : 0 < m₀*s₀)
    (hwidth : 0 < (Fintype.card (sliceData h m₀ N₂ s₀)))
    (α β : ℝ)
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector (stationTarget h m₀ N₂ s₀ t) - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (slots tailBits : ℝ)
    (count : ((primesOverFinset place (𝓞 F)).card : ℝ) *
      Fintype.card (MarkParam I J → Fin (t*d+1)) ≤ (2 : ℝ)^slots)
    (first : -(gain * rad ^ br) + gain * rad ^ (br - 1) + slots + 1 ≤ -tailBits)
    (second : -(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)
      + slots + 1 ≤ -tailBits)
    (room : α + (2 : ℝ)^(-tailBits) + β ≤ (2:ℝ)^(-((u:ℝ)^350)))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    (digits : ℕ) (entryCap : ℝ) (hcap : 1 + 2 / (2 : ℝ)^digits ≤ entryCap)
    (changeBudget : ℝ) (hle : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) ≤ changeBudget)
    (hw : changeBudget + 2 / (2 : ℝ)^digits ≤ entryCap) (hw' : changeBudget ≤ 2^digits)
    (ρ : ℕ) (registerCap : ℝ) (hregister : registerCap ≤ entryCap)
    (common : ∃ copies rep : ℕ, 0 < copies ∧ 0 < rep ∧ 0 < h ∧
      Real.logb 2 ((copies:ℝ)*rep*h) ≤ ((m₀*s₀:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) + 1/(u:ℝ)^201 ∧
      7 + 600*Real.logb 2 u ≤ ((m₀*s₀:ℕ):ℝ)-Real.logb 2 copies-2*Real.logb 2 h ∧
      (ρ:ℝ)/((copies:ℝ)*rep*h) ≤ ((u:ℝ)^500)⁻¹ ∧
      ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (i : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ),
      RegisterModel (Fin h) (Fin rep) h m₀ N₂ s₀ copies digits ρ registerCap
        changeBudget tolerance
        (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
          U modulus hmodulus (canonicalFrame U hu₁) hu₁ i (P v l k) (y i)))
    (pathBudget : ∀ copies rep : ℕ, 0 < copies → 0 < rep → 0 < h →
      Real.logb 2 ((copies:ℝ)*rep*h) ≤ ((m₀*s₀:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) + 1/(u:ℝ)^201 →
      (ρ:ℝ)/((copies:ℝ)*rep*h) ≤ ((u:ℝ)^500)⁻¹ →
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Fin rep × Fin h)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg ∧
    Fintype.card (PairedIndex digits deg K) ≤ 2^u ∧
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β)
    : ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  obtain ⟨copies,rep,hc₀,hr₀,hH₀,hv,hg₀,hrank,terms⟩ := common
  obtain ⟨hm,paired,massBudget⟩ := pathBudget copies rep hc₀ hr₀ hH₀ hv hrank
  exact Q484.HeightGrid.Direct.chosen_receive_price_separate_at (Rep := Fin rep) (Core := Fin h) (copies := copies) (ρ := ρ) row col r f a h m₀ N₂ s₀ p place x t d P cut jetDegree q A mult gain rad br cr dr hg hr U W Φ radius modulus hmodulus hu₁ η ht tolerance res hnear hbad hpaid hint  plane
    u m hu huₜ hm' hq' hs hwidth α β σ₀ M realError realErr hsz herr slots tailBits
    count first second room hc₀ (by simpa using hr₀) (by simpa using hH₀) size
    (by simpa using hv) (by simpa using hg₀) (by simpa using hrank)
    digits entryCap hcap changeBudget hle hw hw'
    (fun y _ _ near v hv j φ => (terms y near v hv j φ).mono le_rfl hregister le_rfl le_rfl)
    hm paired massBudget
end
end Q484.HeightGrid.Direct

