import ArithmeticFromTiers
import JQNRankTrace
namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Real Filter Q484.Scales IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
def tierFiniteWeightedExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E A η exponent : ℝ) (b len : ℕ) (η₀ β E₀ : ℝ) (initial : ℕ → ℝ)
    (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    ∀ (F L : Type) [Field F] [NumberField F] [Fintype L] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*u))
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (originPower : ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (originPower j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-scale))
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F) (hA : ∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (good : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (nonreal : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (closed : ∀ v ∈ places, ∀ i σ, σ ∈ good v i → conjEmbedding σ ∈ good v i)
    (mass : ∀ v ∈ places, ∀ i, radius ^ (-η) ≤
      ∑ _σ ∈ good v i, (1 : ℝ) / (Module.finrank ℚ F : ℝ))
    (samples : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleHeight : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (readMatrix (samples v.val i) (r,s)))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix (samples v.val i) (r,s))‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
    (hSample : sampleHeight ≤ scale * radius^E)
    (node : ∀ v ∈ places, ∀ i σ, σ ∈ good v i →
      tierInput b k len (M j) (D j) η₀ β E₀ α (initial j)
        (some exponent) ((samples v i).map σ)), False

theorem tierFiniteFromWeightedSamples (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p e : ℕ)
    (C E A η exponent : ℝ) (b len : ℕ) (η₀ β E₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ)
    (excluded : tierFiniteExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j) :
    tierFiniteWeightedExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j := by
  unfold tierFiniteWeightedExcluded
  intro U u t scale radius F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
    hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
    hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ X₀ hx₀
    Z₀ hz₀ approx good nonreal closed mass samples sampleHeight den hneD clear height hH ht hSample node
  obtain ⟨reps, sep, weight, _, restrict⟩ :=
    weightedTraceSamples places radius η good nonreal closed mass
  exact excluded F L m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense ultra
    prime hprime compat originPower T coeff hfit hn0 hover hnorm hint hunit w hw₀ hweight₀
    original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ (nonreal σ₀) X₀ hx₀ Z₀ hz₀ approx
    reps sep weight samples sampleHeight den hneD clear height hH ht hSample
    (restrict (fun v i σ => tierInput b k len (M j) (D j) η₀ β E₀ α (initial j)
      (some exponent) ((samples v i).map σ)) node)
end Q484.TraceNext
