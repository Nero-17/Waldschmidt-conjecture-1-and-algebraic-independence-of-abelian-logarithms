import JTNRankTrace
namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Real Filter Q484.Scales IsDedekindDomain
open Q484.Perimeter Asymptotics
open scoped Classical NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
def tierFiniteEmbeddingMassExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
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
    (good : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (weight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      ((good v i).card : ℝ))
    (samples : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleHeight : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (readMatrix (samples v.val i) (r,s)))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix (samples v.val i) (r,s))‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
    (hSample : sampleHeight ≤ scale * radius^E)
    (node : ∀ v ∈ places, ∀ i τ, τ ∈ good v i → conjEmbedding τ ≠ τ ∧ ∃ σ : F →ₐ[ℚ] ℂ, (σ = τ ∨ σ = conjEmbedding τ) ∧
      tierInput b k len (M j) (D j) η₀ β E₀ α (initial j)
        (some exponent) ((samples v i).map σ)), False
theorem tierFiniteFromEmbeddingMass (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p e : ℕ)
    (C E A η exponent : ℝ) (b len : ℕ) (η₀ β E₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ)
    (excluded : tierFiniteCoveredExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j) :
    tierFiniteEmbeddingMassExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j := by
  unfold tierFiniteEmbeddingMassExcluded
  intro U u t scale radius F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
    hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
    hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
    Z₀ hz₀ approx good weight samples sampleHeight den hneD clear height hH ht hSample node
  refine excluded F L m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense ultra
    prime hprime compat originPower T coeff hfit hn0 hover hnorm hint hunit w hw₀ hweight₀
    original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
    good ?_ samples sampleHeight den hneD clear height hH ht hSample node
  intro v hv i
  apply (weight v hv i).trans
  let pairs := (good v i).image
    (fun σ => ({σ, conjEmbedding σ} : Finset (F →ₐ[ℚ] ℂ)))
  have cover : good v i ⊆ pairs.biUnion id := by
    intro σ hσ
    refine Finset.mem_biUnion.mpr ⟨{σ, conjEmbedding σ}, ?_, Finset.mem_insert_self _ _⟩
    exact Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
  have bound : (good v i).card ≤ 2 * pairs.card := by
    calc
      _ ≤ (pairs.biUnion id).card := Finset.card_le_card cover
      _ ≤ ∑ s ∈ pairs, (id s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ pairs, 2 := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
        change ({σ, conjEmbedding σ} : Finset (F →ₐ[ℚ] ℂ)).card ≤ 2
        exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * pairs.card := by simp [Nat.mul_comm]
  exact_mod_cast bound

theorem arithmeticFromEmbeddingMassTiers {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ (b len : ℕ) (η₀ β E₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 0 ≤ E₀ → 
    (∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) →
    ∀ᶠ j in atTop,
    tierComplexExcluded M D k α e C b len η₀ β E₀ initial j ∧
    tierFiniteEmbeddingMassExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j  := by
  obtain ⟨exponent, hp, both⟩ := arithmeticFromCoveredTiers hm hd hr hl hk ha ha1 p e C E A η
    hE hη targets data ext flux seed
  refine ⟨exponent, hp, ?_⟩
  intro b len η₀ β E₀ initial hη₀ hE₀ hinit
  filter_upwards [both b len η₀ β E₀ initial hη₀ hE₀ hinit] with j hj
  exact ⟨hj.1, tierFiniteFromEmbeddingMass M D k α p e C E A η exponent b len η₀ β E₀ initial j hj.2⟩
end Q484.TraceNext


