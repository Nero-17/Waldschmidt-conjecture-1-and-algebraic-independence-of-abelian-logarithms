import ArithmeticFromTiers

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Real Filter Q484.Scales IsDedekindDomain
open scoped Classical NumberField

theorem selectModelSide {F : Type} [Field F] [NumberField F]
    (orbits : Finset (Finset (F →ₐ[ℚ] ℂ))) (model : (F →ₐ[ℚ] ℂ) → Prop)
    (input : ∀ s ∈ orbits, ∃ σ : F →ₐ[ℚ] ℂ,
      conjEmbedding σ ≠ σ ∧ s = {σ, conjEmbedding σ} ∧ model σ) :
    ∃ r : Finset (F →ₐ[ℚ] ℂ), (∀ σ ∈ r, conjEmbedding σ ∉ r) ∧
      r.card = orbits.card ∧ ∀ σ ∈ r, model σ := by
  classical
  have pick : ∀ s : ↥orbits, ∃ σ : F →ₐ[ℚ] ℂ,
      conjEmbedding σ ≠ σ ∧ s.val = {σ, conjEmbedding σ} ∧ model σ :=
    fun s => input s.val s.property
  choose f hf using pick
  have inj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    rw [(hf s).2.1, (hf t).2.1, h]
  refine ⟨orbits.attach.image f, ?_, ?_, ?_⟩
  · intro σ hσ hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hc
    have inv : conjEmbedding (conjEmbedding (f s)) = f s := by
      apply AlgHom.ext
      intro x
      change star (star (f s x)) = f s x
      exact star_star _
    have eq : t = s := by
      apply Subtype.ext
      rw [(hf t).2.1, (hf s).2.1, ht, inv]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    exact (hf s).1 (ht.symm.trans (congrArg f eq))
  · rw [Finset.card_image_of_injective _ inj, Finset.card_attach]
  · intro σ hσ
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hσ
    exact (hf s).2.2

end Q484.TraceNext
namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Real Filter Q484.Scales IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
def tierFiniteOneSidedExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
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
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (orbits : Ideal (𝓞 F) → L → Finset (Finset (F →ₐ[ℚ] ℂ)))
    (weight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((orbits v i).card : ℝ))
    (samples : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleHeight : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (readMatrix (samples v.val i) (r,s)))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix (samples v.val i) (r,s))‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
    (hSample : sampleHeight ≤ scale * radius^E)
    (node : ∀ v ∈ places, ∀ i s, s ∈ orbits v i → ∃ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ ∧ s = {σ, conjEmbedding σ} ∧
      tierInput b k len (M j) (D j) η₀ β E₀ α (initial j)
        (some exponent) ((samples v i).map σ)), False
theorem tierFiniteFromOneSide (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p e : ℕ)
    (C E A η exponent : ℝ) (b len : ℕ) (η₀ β E₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ)
    (excluded : tierFiniteExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j) :
    tierFiniteOneSidedExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j := by
  unfold tierFiniteOneSidedExcluded
  intro U u t scale radius F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
    hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
    hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
    Z₀ hz₀ approx orbits weight samples sampleHeight den hneD clear height hH ht hSample node
  let model := fun v i (σ : F →ₐ[ℚ] ℂ) => tierInput b k len (M j) (D j) η₀ β E₀ α
    (initial j) (some exponent) ((samples v i).map σ)
  have chooseSide : ∀ v : Ideal (𝓞 F), ∀ i : L, ∃ r : Finset (F →ₐ[ℚ] ℂ),
      v ∈ places → (∀ σ ∈ r, conjEmbedding σ ∉ r) ∧
        r.card = (orbits v i).card ∧ ∀ σ ∈ r, model v i σ := by
    intro v i
    by_cases hv : v ∈ places
    · obtain ⟨r, hr⟩ := selectModelSide (orbits v i) (model v i) (node v hv i)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose reps hr using chooseSide
  have sep := fun v (hv : v ∈ places) i => (hr v i hv).1
  have mass : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ) := by
    intro v hv i
    rw [(hr v i hv).2.1]
    exact weight v hv i
  refine excluded F L m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense ultra
    prime hprime compat originPower T coeff hfit hn0 hover hnorm hint hunit w hw₀ hweight₀
    original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
    reps sep mass samples sampleHeight den hneD clear height hH ht hSample ?_
  exact fun v hv i => (hr v i hv).2.2
end Q484.TraceNext
