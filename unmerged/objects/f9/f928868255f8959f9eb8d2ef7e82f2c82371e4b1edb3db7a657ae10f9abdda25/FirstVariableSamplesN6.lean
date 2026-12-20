import Q484.Unnumbered20.FirstVariableN6
namespace Q484.Unnumbered
open Q484.TraceComplex Q484.Local
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

theorem firstVariableSamplesN6 {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (e : ℕ) (C : ℝ)
    (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    ∀ (power : ℕ) (slack fraction gain : ℕ → ℝ),
    slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201) →
    fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹) →
    Tendsto gain atTop atTop → ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * D j ^ (2*α)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (samples i j)) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (samples i j)‖) ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (approx : let X : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => σ₀ (readMatrix samples z))
      let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
      ‖X - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (hOrig : H ≤ (M j:ℝ) * radius^C) (hw₀ : (D j)^(-α) ≤ w)
    (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ σ, represented reps σ →
      core (conjEmbedding σ) = core σ ∧ rep (conjEmbedding σ) = rep σ ∧
      copies (conjEmbedding σ) = copies σ ∧ rank (conjEmbedding σ) = rank σ)
    (shape : ∀ σ,
      let A := copies σ
      let I := rep σ
      let H := core σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
      gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
      (rank σ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j)
    (model : ∀ σ, σ ∈ reps →
      RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ (copies σ)
        (rank σ) cap ((2 : ℝ)^(-scale)) (samples.map σ)), False := by
  intro power slack fraction gain hs hf hg
  filter_upwards [firstVariableN6 hm hd hr hl hk ha ha1 e C ext priced flat
    power slack fraction gain hs hf hg] with j hj
  intro U u t scale radius cap F instF nf m n N ℓ hfield hdim0 hwidth fw samples G hG clear
    H height σ₀ hne approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model
  let X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
    fun σ => WithLp.toLp 2 (fun z => σ (readMatrix samples z))
  let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
    WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
  have hH : normalizedLogNorm G / Real.log 2 ≤ H := by
    let i : Row m ℓ := fun _ _ => 0
    let q : Col n m N ℓ := fun _ => ⟨0,hdim0⟩
    have hh : normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖σ₀ (readMatrix samples (i,q))‖) ≤ H := height σ₀ _ _
    exact (le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) (le_max_left _ _))).trans hh
  exact hj F m n N ℓ hfield hdim0 hwidth fw samples G hG (fun _ _ => clear _ _) H
    (fun σ _ _ => height σ _ _) hH σ₀ hne X (fun _ _ _ => rfl) Z (fun _ _ => rfl)
    approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model

#print axioms firstVariableSamplesN6
end Q484.Unnumbered
