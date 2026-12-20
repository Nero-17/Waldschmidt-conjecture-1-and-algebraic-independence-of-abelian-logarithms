import Q484.Unnumbered.NormalFirstN6
import Q484.Unnumbered20.BoundaryPaperN6

namespace Q484.Unnumbered
open Filter Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Perimeter
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor
open Q484.Spectral Q484.Smooth Q484.Readout Q484.TraceComplex Real Q484.Unnumbered20
open scoped NumberField Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem firstBoundaryN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F I H : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (scale radius a₀ : ℝ) (hp : 0 ≤ scale) (hr : 8 ≤ radius)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (heightBound : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ heightBound)
    (hH : normalizedLogNorm G / Real.log 2 ≤ heightBound)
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
    (traceBudget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * heightBound ≤ w * (scale / 3))
    (charge : Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (1 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * (2 : ℝ)^heightBound) ^ t) ≤ a₀)
    (modelCharge : Fintype.card (F →ₐ[ℚ] ℂ) *
      (Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        ((2:ℝ)^(-scale/2) * t * (1 + (2:ℝ)^heightBound)^t)) ≤ (2:ℝ)^(-(u^390)))
    (imag : F) (himag : imag ^ 2 = -1)
    (model : ∀ σ, represented reps σ →
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ)^(-scale)) (samples.map σ))
    (hw₁ : (2 : ℝ)^(scale * radius^((0:ℝ) + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw₂ : (2 : ℝ)^(scale * radius^((0:ℝ) + 0 + 2)) ≤ 2^digits),
    a₀ ≤ (2:ℝ)^(-(u^380)) →
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ 2^(stage^2) → False := by
  filter_upwards [boundary_paper_obstructionN6 paper hk ha C] with i source
  intro stage t q digits B u F I H fF nf fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd fw scale radius a₀ hp hr samples G hG clear heightBound
    height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw traceBudget charge modelCharge imag himag model hw₁ hw₂ ha₀ hterms
  obtain ⟨Y,hy,exactModel,traceResult⟩ := normalFirstN6 fw q t scale radius u a₀ hp hr
    samples G hG clear heightBound height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw
    traceBudget charge modelCharge imag himag model
  let places : Finset (Ideal (𝓞 F)) := {⊥}
  letI : Nonempty (↥places × Unit × (F →ₐ[ℚ] ℂ)) := ⟨⟨⟨⊥, by simp [places]⟩,(),σ₀⟩⟩
  have hcount : Fintype.card (↥places × Unit × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) := by
    simpa [places,Fintype.card_prod] using hterms
  exact source (F:=F) (L:=Unit) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd (fun _ _ => represented reps) places (fun _ _ => Y)
    (fun _ _ _ => represented_stable reps) (fun _ _ => hy) (fun _ _ _ => exactModel)
    scale radius 0 0 hw₁ hw₂ a₀ ha₀ hcount traceResult

#print axioms firstBoundaryN6
end Q484.Unnumbered
