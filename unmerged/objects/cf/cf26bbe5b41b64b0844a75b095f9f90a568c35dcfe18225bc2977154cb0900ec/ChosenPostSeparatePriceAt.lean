import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.HeightFull.ChosenPostSeparateStationAt

import Q484.SignedFull.Price
import Q484.SignedFull.PriceBudget
import Q484.HeightGrid.StationTarget
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)


set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8000 in
theorem chosen_receive_price_separate_at (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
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
    {Rep Core : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    {copies ρ : ℕ} (copiesPos : 0 < copies) (repPos : 0 < Fintype.card Rep)
    (corePos : 0 < Fintype.card Core)
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    (vol : Real.logb 2 ((copies:ℝ)*Fintype.card Rep*Fintype.card Core) ≤
      ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) + 1/(u:ℝ)^201)
    (gap : 7 + 600 * Real.logb 2 u ≤ ((m₀*s₀ : ℕ):ℝ) - Real.logb 2 copies -
      2 * Real.logb 2 (Fintype.card Core))
    (rank : (ρ:ℝ) / ((copies:ℝ)*Fintype.card Rep*Fintype.card Core) ≤ ((u:ℝ)^500)⁻¹)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    (digits : ℕ) (entryCap : ℝ) (hcap : 1 + 2 / (2 : ℝ)^digits ≤ entryCap)
    (changeBudget : ℝ) (hle : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) ≤ changeBudget)
    (hw : changeBudget + 2 / (2 : ℝ)^digits ≤ entryCap) (hw' : changeBudget ≤ 2^digits)
    (terms : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (i : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ),
      RegisterModel Core Rep h m₀ N₂ s₀ copies digits ρ entryCap
        changeBudget tolerance
        (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
          U modulus hmodulus (canonicalFrame U hu₁) hu₁ i (P v l k) (y i))) :
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Rep × Core)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg →
    Fintype.card (PairedIndex digits deg K) ≤ 2^u →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  intro s X Y K State deg mass hm paired massBudget
  letI := plane.inhabitedSystems
  have htU : (t:ℝ) ≤ 2 * (u:ℝ)^100 := by
    rw [huₜ,Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨family,repeatCount,C,aux,hrepeat,hdU,_,diag,atg,lower,tree,extn,wires,hdim,hgap,
      hstation,hstation₀,haux₀,hcard,haux,hrank⟩ :=
    cm_station_price (Rep := Rep) (Core := Core) plane copiesPos repPos corePos hwidth hu hs htU
      size vol gap rank
  obtain ⟨hq,hD,htol₀,hbudget,htol,hsmall,budget,ho⟩ :=
    cm_price_budget family huₜ hm' hq' paired
  obtain ⟨j,hj⟩ := stationTarget_one t hwidth
  exact Q484.HeightGrid.Direct.chosen_receive_station_separate_at (Rep := Rep) (Core := Core) (copies := copies) (ρ := ρ) row col r f a h m₀ N₂ s₀ p place x t d P cut jetDegree q A mult gain rad br cr dr hg hr U W Φ radius modulus hmodulus hu₁ η ht tolerance res hnear hbad hpaid hint family
    (stationTarget h m₀ N₂ s₀ t) j hj m (Nat.cast_pos.mpr hm') hq
    (stationTarget_identity h m₀ N₂ s₀ t) hwidth hdU htU diag atg C aux _ rfl hdim hgap
    ((u:ℝ)^2) ((2:ℝ)^(-((u:ℝ)^350))) (4*(u:ℝ)^102) hD hq' htol₀ hbudget
    α β σ₀ M realError realErr hsz herr slots tailBits count first second room htol hsmall budget
    hrepeat lower tree extn wires hstation hstation₀ haux₀ hcard haux hrank digits entryCap
    hcap changeBudget hle hw hw' terms hm ho massBudget

end
end Q484.HeightGrid.Direct

