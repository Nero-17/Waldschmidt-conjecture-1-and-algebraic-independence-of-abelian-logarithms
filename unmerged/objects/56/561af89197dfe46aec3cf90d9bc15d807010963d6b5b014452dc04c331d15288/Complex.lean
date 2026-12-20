import Q484.TraceComplex.Arithtrace
namespace Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

theorem complexReadout {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (e : ℕ) (C : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (slack fraction gain : ℕ → ℝ)
    (hslack : slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201))
    (hfraction : fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹))
    (hgain : Tendsto gain atTop atTop) :
    ∀ᶠ j in atTop,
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
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (approx : ‖(WithLp.toLp 2 (fun ij : ReadIndex n m N ℓ =>
          σ₀ (readMatrix samples ij)) : EuclideanSpace ℂ (ReadIndex n m N ℓ)) -
        (WithLp.toLp 2 (fun ij : ReadIndex n m N ℓ => stationIdentity ij.1 ij.2) :
          EuclideanSpace ℂ (ReadIndex n m N ℓ))‖ ≤
        (2 : ℝ) ^ (-(u ^ 400)) * ‖(WithLp.toLp 2 (fun ij : ReadIndex n m N ℓ =>
          stationIdentity ij.1 ij.2) : EuclideanSpace ℂ (ReadIndex n m N ℓ))‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (hw : (D j)^(-α) * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (hOrig : H ≤ (M j:ℝ) * radius^C)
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
  filter_upwards [complexObstruction hm hd hr hl hk ha ha1 e C targets data ext flux seed
    power slack fraction gain hslack hfraction hgain] with j hj
  dsimp only at hj ⊢
  intro F instF instNF m n N ℓ hfield hdim0 hwidth fw samples
    G hG clear H height hH σ₀ hne approx reps hsep hbad hw hOrig core rep copies rank hdims shape model
  exact hj F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height hH σ₀ hne
    (fun σ => WithLp.toLp 2 (fun ij => σ (readMatrix samples ij))) (fun _ _ _ => rfl)
    (WithLp.toLp 2 (fun ij => stationIdentity ij.1 ij.2)) (fun _ _ => rfl)
    approx reps hsep hbad ((D j)^(-α)) hw hOrig le_rfl core rep copies rank hdims shape model

#print axioms complexReadout
end Q484.TraceComplex
