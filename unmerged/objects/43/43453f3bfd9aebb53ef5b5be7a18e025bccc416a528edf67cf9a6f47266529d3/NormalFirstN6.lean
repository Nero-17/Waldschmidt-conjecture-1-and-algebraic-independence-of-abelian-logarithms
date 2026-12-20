import Q484.Unnumbered20.NormalRegisterTrace
import Q484.TraceComplex.Trace

namespace Q484.Unnumbered
open Q484.Quant Q484.TraceFull Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth
open Q484.ExtensionsFull Q484.Readout Q484.TraceComplex Real
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F] {n m N ℓ : ℕ}
  {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {copies digits width : ℕ} {entryBound cost : ℝ}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem normalFirstN6 (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (scale radius u a₀ : ℝ) (hp : 0 ≤ scale) (hr : 8 ≤ radius)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (budget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H ≤ w * (scale / 3))
    (charge : Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (1 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * (2 : ℝ)^H) ^ t) ≤ a₀)
    (modelCharge : Fintype.card (F →ₐ[ℚ] ℂ) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        ((2:ℝ)^(-scale/2) * t * (1 + (2:ℝ)^H)^t)) ≤ (2:ℝ)^(-(u^390)))
    (imag : F) (himag : imag ^ 2 = -1)
    (model : ∀ σ, represented reps σ →
      RegisterModel Core Rep n m N ℓ copies digits width entryBound cost
        ((2 : ℝ)^(-scale)) (samples.map σ)) :
    ∃ Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
      (∀ σ a b, Y (conjEmbedding σ) a b = star (Y σ a b)) ∧
      (∀ σ, represented reps σ →
        RegisterModel Core Rep n m N ℓ copies digits width entryBound cost 0 (Y σ)) ∧
      TraceConclusion q t ({⊥} : Finset (Ideal (𝓞 F))) scale radius 0 0 u a₀
        (fun _ (_ : Unit) => represented reps)
        (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
        (fun _ _ σ ab => Y σ ab.1 ab.2)
        (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
          streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) := by
  obtain ⟨W,hW⟩ := select_exact (represented reps)
    (fun σ => samples.map σ) _ model
  let Y := orient imag W
  have hY (σ) (hσ : represented reps σ) :
      RegisterModel Core Rep n m N ℓ copies digits width entryBound cost 0 (Y σ) ∧
      ∀ a b, ‖σ (samples a b) - Y σ a b‖ ≤ (2 : ℝ)^(-scale) := by
    unfold Y
    rcases orient_cases imag W σ with eq | eq
    · rw [eq]
      exact hW σ hσ
    · rw [eq]
      obtain ⟨h₁,h₂⟩ := hW (conjEmbedding σ) (represented_stable reps σ hσ)
      refine ⟨registerModel_conj h₁,fun a b => ?_⟩
      have hh := h₂ a b
      change ‖star (σ (samples a b)) - W (conjEmbedding σ) a b‖ ≤ _ at hh
      change ‖σ (samples a b) - star (W (conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact hh
  refine ⟨Y,orient_conj imag himag W,fun σ hσ => (hY σ hσ).1,?_⟩
  obtain ⟨lift,T,hl,ht,he⟩ := complexTrace fw q t scale radius u a₀ hp hr
    samples G hG clear H height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw
    budget charge modelCharge Y (fun σ hσ => (hY σ hσ).2)
  refine ⟨lift,T,hl,ht,fun rounded => ?_⟩
  have same (σ : F →ₐ[ℚ] ℂ) :
      sampleTensorFrob (stationRead (sliceRead n m N ℓ)) t (sliceVector (Y σ)) =
      sampleTensorFrob (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
        t (fun ab => Y σ ab.1 ab.2) := by
    apply PiLp.ext
    rintro ⟨r,c⟩
    rw [station_tensor_apply]
    rfl
  have result := he rounded
  simp only [same] at result
  exact result

#print axioms normalFirstN6
end Q484.Unnumbered
