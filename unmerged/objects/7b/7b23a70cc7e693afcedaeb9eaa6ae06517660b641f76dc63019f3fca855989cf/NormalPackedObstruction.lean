import Q484.Unnumbered20.NormalProfileObstruction
import Q484.ExtensionsFull.Dimensions
import Q484.Quant.DiscWidth
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [NumberField F] [Fintype L]

theorem normal_packed_obstruction {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ stage t digits m n N ℓ : ℕ} {B : ℝ}
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v i τ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, good v i τ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (precision q : ℕ) (a₀ u W P threshold : ℝ) (cost : Q484.MovingCompare.CostProfile (stage : ℝ) W q P threshold)
    (hprecisionPos : 0 < (precision : ℝ)) (hprec : (precision : ℝ) ≤ W)
    (ht : (stage : ℝ)^100 = (t : ℝ)) :
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n m N ℓ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) *
      (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    ATGBudget precision q (m*ℓ) d t digits degree (↥places × L × (F →ₐ[ℚ] ℂ))
      0 3 0 ((Real.sqrt (1 + 4 * (((stage : ℝ)^20)⁻¹)^2) - 1)/2)
      ((2:ℝ)^(-((stage : ℝ)^350))) (4*(stage : ℝ)^102) ((stage : ℝ)^4) →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) * (2 * coeffMass / (2 : ℝ)^precision)) ≤ (2:ℝ)^(-((stage : ℝ)^350)) →
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
    False := by
  obtain ⟨r,c,aux,hr,_,hc₀,haux₀,hc,hdim,hgap,hcard,haux,hrank⟩ := sizes
  obtain ⟨hsU,hdim0,_,hentry⟩ := disc_width hn hN hgrid
  refine normal_profile_obstruction (I := I) (H := H) (t := t) hr hs hu
    (by exact_mod_cast hsU) targets ord ext terminal c aux hc hc₀ haux₀ ?_ ?_ ?_
    budget hC hB hd good places Y stable hy model scale radius β γ hw hw' precision q
    a₀ u W P threshold cost hdim0 hprecisionPos hprec hdim hgap ht hentry
  · simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hcard
  · simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using haux
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (Nat.cast_le.mpr hwidth).trans hrank

#print axioms normal_packed_obstruction
end Q484.Unnumbered20
