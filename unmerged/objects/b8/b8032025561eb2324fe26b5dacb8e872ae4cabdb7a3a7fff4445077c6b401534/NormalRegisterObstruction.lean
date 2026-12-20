import Q484.Unnumbered20.NormalRoundObstruction
import Q484.Unnumbered20.NormalRegister
import Q484.Unnumbered20.NormalStationTree
import Q484.ExtensionsFull.Round
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [NumberField F] [Fintype L]

theorem normal_register_obstruction {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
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
    (precision q : ℕ) (overhead K tol Dhalf a₀ u : ℝ) (ho₀ : 0 ≤ overhead)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ)) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (hdim : c + aux ≤ ((m*ℓ : ℕ) : ℝ) + log (Fintype.card (sliceData n m N ℓ)) / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ ((m*ℓ : ℕ) : ℝ) - 2 * aux)
    (hk : K ≤ U^3) (hl : 3 ≤ K) (ht : U^100 ≤ (t : ℝ))
    (hsize : log (Fintype.card (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) /
      log 2 ≤ K * U^101)
    (hD : 0 < Dhalf) (hq' : precision * Dhalf ≤ q)
    (hsmall : ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1)
    (hover : overhead ≤ K * U) :
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n m N ℓ)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) *
      (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    3 * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) d t)) * (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
    False := by
  intro State d degree mass coeffMass loss hprecision ho htail conclusion
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨D,P,Q,R,A₀,z,hm,hz,hr,he,upper⟩ :=
    normal_register_mask (t := t) hrepeat hs hu hsU ord ext terminal c aux hc hc₀ haux₀
      hcard haux hrank budget hC hB hd (fun k : T => good k.1.val k.2.1 k.2.2)
      (fun k => Y k.1.val k.2.1 k.2.2) (fun k => model k.1.val k.1.property k.2.1 k.2.2)
  obtain ⟨len,tree,hlen⟩ := normal_station_tree hs hu hsU
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsU
  have hn := edgeExpense_nonneg (t := t) (U := U) hc₀ haux₀ hend hmono
  refine normal_round_obstruction (H := n) (m := m) (N := N) (s := ℓ) (t := t)
    good places entryRead (fun v i τ ab => Y v i τ ab.1 ab.2) stable
    (fun v _ i τ _ => hy v i τ) digits B scale radius β γ
    (by linarith [show 0 ≤ 2 / (2:ℝ)^digits by positivity]) hw hw' targets ord ext terminal
    U c aux _ K len _ hn tree entryMask (.inl false) (.inl true) rfl rfl D P Q R A₀ z hm hz hr he upper
    precision overhead (add_nonneg hn ho₀) q hdim0 hprecisionPos hq hs hu hsU rfl hdim hgap
    hk (hlen.trans hl) ht ?_ tol Dhalf hD hq' hsmall hover rfl a₀ u hprecision ?_ htail conclusion
  · unfold siteDiameter
    rw [stationDiameter hs hu hsU, one_mul]
    exact hsize
  · refine (mul_le_mul_of_nonneg_right hlen ?_).trans ho
    apply div_nonneg _ (log_nonneg (by norm_num))
    apply log_nonneg
    exact_mod_cast (show 1 ≤ Fintype.card (PairedIndex digits degree T) from Fintype.card_pos)

#print axioms normal_register_obstruction
end Q484.Unnumbered20


