import Q484.Unnumbered20.NormalPackedObstruction
import Q484.TraceFull.AsymRound
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


theorem normal_paper_obstruction
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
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
    (a₀ : ℝ), a₀ ≤ (2:ℝ)^(-(u^380)) →
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) →
    let d := Fintype.card (sliceData n m N ℓ)
    TraceConclusion q t places scale radius β γ u a₀ good
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
    False := by
  filter_upwards [asymRound paper hk C, eventuallyATG paper hk ha, moving_cost_profile paper hk ha 0,
    paper.m_top.eventually (eventually_ge_atTop 1)] with i tail atg profile hpos
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets ord ext terminal sizes hwidth hn hN hgrid
    budget hC hB hd good places ne Y stable hy model scale radius β γ hw hw' a₀ ha₀ hterms
    d conclusion
  obtain ⟨hsteps,hdim,hcard,hentry⟩ := disc_width hn hN hgrid
  have hu8 : 8 ≤ stage := by exact_mod_cast (show (8:ℝ) ≤ stage by linarith)
  have hs2 : stage ≤ stage^2 := Nat.le_self_pow (by decide) _
  let degree := 1 + t * (2 + 2*(m*ℓ))
  have hstate : Fintype.card (Fin A × (I × H)) + Fintype.card (Fin ρ) ≤ 2^(2*stage^2) := by
    obtain ⟨_,_,_,_,cap,_⟩ := sizes
    simp only [Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc]
    exact ((Nat.add_le_add_left hwidth _).trans cap).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hs2))
  obtain ⟨hprec,htail⟩ := tail (I := Fin A × (I × H)) (J := Fin ρ)
    (T := ↥places × L × (F →ₐ[ℚ] ℂ)) (m*ℓ) d t a₀ (hsteps.trans hs2)
    (hcard.trans (Nat.pow_le_pow_right (by decide) hs2)) le_rfl hstate hterms ha₀
  have hdeg : degree ≤ stage^104 :=
    asymRoundDegree hu8 (hsteps.trans hs2) le_rfl
  have hp : 0 < (seq i : ℝ) := Nat.cast_pos.mpr hpos
  refine normal_packed_obstruction (t := t) hs hu targets ord ext terminal sizes hwidth hn hN hgrid
    budget hC hB hd good places Y stable hy model scale radius β γ hw hw' (seq i) q a₀ u
    _ _ _ profile hp ?_ (by unfold t; rw [Nat.cast_pow]) hprec ?_ htail conclusion
  · change (seq i : ℝ) ≤ (seq i : ℝ) * smoothR (seq i)^(0:ℝ)
    simp
  · exact atg (m*ℓ) d digits degree (↥places × L × (F →ₐ[ℚ] ℂ)) 0 3 0
      hdim hentry le_rfl hdeg hterms le_rfl (by positivity) (by norm_num) le_rfl (by norm_num)

#print axioms normal_paper_obstruction
end Q484.Unnumbered20



