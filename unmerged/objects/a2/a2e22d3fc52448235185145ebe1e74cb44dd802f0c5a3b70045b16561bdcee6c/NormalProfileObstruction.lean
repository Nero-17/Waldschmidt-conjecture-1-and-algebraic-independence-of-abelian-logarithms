import Q484.Unnumbered20.NormalRegisterObstruction
import Q484.TraceFull.AsymATG
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [NumberField F] [Fintype L]

theorem normal_profile_obstruction {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r t digits m n N ℓ : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ}
    (hs : 0 < m*ℓ) (hu : 40 ≤ U) (hsU : ((m*ℓ : ℕ) : ℝ) ≤ U)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (c aux : ℝ)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r (m*ℓ)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r (m*ℓ)) × H) * (U ^ 500)⁻¹)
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
    (precision q : ℕ) (a₀ u W P threshold : ℝ) (cost : Q484.MovingCompare.CostProfile U W q P threshold)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ)) (hprecisionPos : 0 < (precision : ℝ)) (hprec : (precision : ℝ) ≤ W)
    (hdim : c + aux ≤ ((m*ℓ : ℕ) : ℝ) + log (Fintype.card (sliceData n m N ℓ)) / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ ((m*ℓ : ℕ) : ℝ) - 2 * aux)
    (ht : U^100 = (t : ℝ))
    (hentry : 3 * ((m*ℓ : ℕ) : ℝ) + 2 * (log (Fintype.card (sliceData n m N ℓ)) / log 2) ≤ 2*U) :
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
      0 3 0 ((Real.sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1)/2)
      ((2:ℝ)^(-(U^350))) (4*U^102) (U^4) →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) * (2 * coeffMass / (2 : ℝ)^precision)) ≤ (2:ℝ)^(-(U^350)) →
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
    False := by
  intro State d degree mass coeffMass loss hprecision atg htail conclusion
  have hup : 0 < U := by linarith
  have hu1 : 1 ≤ U := by linarith
  have h3 : 3 ≤ U^3 := (show 3 ≤ U by linarith).trans (le_self_pow₀ hu1 (by decide))
  refine normal_register_obstruction (t := t) hrepeat hs hu hsU targets ord ext terminal
    c aux hc hc₀ haux₀ hcard haux hrank budget hC hB hd good places Y stable hy model
    scale radius β γ hw hw' precision q (U^4) (U^3) ((2:ℝ)^(-(U^350))) (4*U^102)
    a₀ u (by positivity) hdim0 hprecisionPos cost.hq hdim hgap le_rfl h3 ht.le ?_
    cost.hA (cost.hbig precision hprec) (cost.hfinal _ (pow_le_pow_right₀ hu1 (by decide)))
    (by exact le_of_eq (by ring)) hprecision atg.ho htail conclusion
  rw [log_chainEntries _ _ _ hdim0]
  have size := (disc_size (ideal := 0) (diam := 1) cost.hu hdim0 ht.ge hentry
    le_rfl (by linarith) (by norm_num) (by norm_num)).2
  simp only [mul_zero,zero_add,one_mul] at size
  exact size.trans ((pow_le_pow_right₀ hu1 (show 102 ≤ 3+101 by decide)).trans_eq (pow_add U 3 101))

#print axioms normal_profile_obstruction
end Q484.Unnumbered20
