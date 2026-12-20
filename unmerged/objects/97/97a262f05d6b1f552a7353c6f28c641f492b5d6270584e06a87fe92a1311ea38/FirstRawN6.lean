import Q484.Unnumbered20.FirstCanonicalN6
import Q484.Spectral.N6CanonicalExtension
import Q484.Unnumbered.FirstChargeN6
import Q484.Spectral.N6SharedBoundary
import Q484.HeightFull.N6PlanePullback
import Q484.Unnumbered.FirstBoundaryN6
import Q484.TraceComplex.Paper
namespace Q484.Unnumbered
open Filter Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Perimeter
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor
open Q484.Spectral Q484.Smooth Q484.Readout Q484.TraceComplex Real Q484.Unnumbered20
open scoped NumberField Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem firstRawN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (e power : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let scale := Q484.Scales.precision a (seq i) (D i)
    let radius := smoothR (seq i)



    let u := (stage : ℝ)
    ∀ {F I H : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^e)
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (fw : Q484.Local.complexBallApproximation F)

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
    (hOrig : heightBound ≤ (seq i:ℝ) * radius^c) (hw₀ : (D i : ℝ)^(-a) / 2 ≤ w)
    (imag : F) (himag : imag ^ 2 = -1)
    (model : ∀ σ, σ ∈ reps →
      RawModel H I n m N ℓ A ρ budget
        ((2 : ℝ)^(-scale)) (samples.map σ)), False := by
  obtain ⟨C,hsymbols⟩ := asymSymbols paper hk a 0 0 power

  filter_upwards [firstBoundaryN6 paper hk ha C, hsymbols, asymComplexBudget paper hk ha e c,
    asymComplexCharge paper hk ha c e, asymCharge paper hk ha c e,
    ((U_top hk).comp paper.m_top).eventually (eventually_ge_atTop 40),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 8),
    paper.m_top.eventually (Q484.Scales.grid_size hk e)] with i source symbols orig extra charge hU hradius hgrid₀
  intro stage scale radius u F I H fF nf fI dI fH dH A ρ m n N ℓ hs hfield hdim hdims ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap fw samples G hG clear heightBound
    height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw hOrig hw₀ imag himag model
  change 40 ≤ stage at hU
  change 8 ≤ radius at hradius
  let d := Fintype.card (sliceData n m N ℓ)
  have hp : 0 ≤ scale := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨hbits,hd',_⟩ := widthExtras hdims hdim hU
  obtain ⟨hqScale,origBudget⟩ := orig F heightBound w hfield hOrig hw₀
  have hcharge := charge (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) heightBound Z hbits hd'
    (fieldExtras hfield) hOrig (by intro r l; rw [hz,stationIdentity]; split <;> simp)
  have hextra := extra (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) heightBound scale hbits hd'
    (fieldExtras hfield) hOrig hqScale
  obtain ⟨_,hcoeff,hcoeff',_,hc⟩ := symbols
  obtain ⟨hB,hd⟩ := hc budget hcap
  have hu : 40 ≤ (stage : ℝ) := by exact_mod_cast hU
  have h1 : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ stage)
  have hU2 : stage ≤ stage^2 := by nlinarith
  have hterms : Fintype.card (F →ₐ[ℚ] ℂ) ≤ 2^(stage^2) :=
    (fieldExtras hfield).trans (hgrid₀.trans (Nat.pow_le_pow_right (by decide) hU2))
  have full : ∀ σ, represented reps σ →
      RegisterModel H I n m N ℓ A (2^stage) ρ ((2:ℝ)^((seq i)^C)) budget
        ((2 : ℝ)^(-scale)) (samples.map σ) := by
    intro σ hσ
    rcases hσ with h | h
    · exact rawModel_register hB hd (model σ h)
    · have hcj := registerModel_conj (rawModel_register hB hd (model (conjEmbedding σ) h))
      have eq : (samples.map (conjEmbedding σ)).map (starRingEnd ℂ) = samples.map σ := by
        ext a b
        change star (star (σ (samples a b))) = σ (samples a b)
        exact star_star _
      rw [eq] at hcj
      exact hcj
  obtain ⟨data,_,terminal⟩ := n6SharedBoundary n6CompleteTargets n6CatTargets n6CatSubset n6CompleteData (n6CanonicalExtension ext) priced
  obtain ⟨plane⟩ := Q484.HeightFull.n6PlanePullback n6CompleteTargets n6CompleteData flat
  refine source (F:=F) (I:=I) (H:=H) A ρ m n N ℓ hs hu n6CatTargets data plane n6CatTargets ?_ (fun _ h => h.2) terminal
    sizes hwidth hn hN hgrid budget hC hB hd fw scale radius ((2:ℝ)^(-(u^390))) hp hradius samples G hG clear heightBound
    height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw origBudget hcharge hextra imag himag full hcoeff hcoeff'
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (pow_le_pow_right₀ h1 (by decide : 380 ≤ 390)))) hterms
  intro T hT S fin q
  exact ⟨T,hT,q,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

#print axioms firstRawN6
end Q484.Unnumbered

