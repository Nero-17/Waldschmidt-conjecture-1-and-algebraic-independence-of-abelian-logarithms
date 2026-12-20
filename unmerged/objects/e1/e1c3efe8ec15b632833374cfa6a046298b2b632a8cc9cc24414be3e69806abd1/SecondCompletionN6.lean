import Q484.Unnumbered20.SecondCanonicalN6
import Q484.Division.Receive
import Q484.Tensor.JointBits
import Q484.Division.IntegralNorm
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
open IsDedekindDomain

theorem second_mem_prime {F : Type} [Field F] [NumberField F] (p : ℕ)
    (v : Ideal (𝓞 F)) [v.LiesOver (Ideal.span {(p : ℤ)})] : (p : 𝓞 F) ∈ v := by
  have hm := (Ideal.mem_of_liesOver v (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.mem_span_singleton_self _)
  rwa [map_natCast] at hm

theorem secondCompletionN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ C : ℕ, ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → L → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^E₀)

    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (primePlace : ↥places → HeightOneSpectrum (𝓞 F))
    (placeEq : ∀ v, (primePlace v).asIdeal = v.val)
    (mem : ∀ v, (prime : 𝓞 F) ∈ (primePlace v).asIdeal)
    (coeff : ∀ v, L → ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)))
    (fit : ∀ v j, let e := algebraMap F (ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)))
                  ‖e (raw j) - ∑ i, coeff v i * e
                    (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨C,β,hβ,run⟩ := secondCanonicalN6 paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces raw sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx primePlace placeEq mem coeff fit
  let q := upperQ a (seq i) (D i)
  let K := fun v => ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v))
  let embed := fun v => algebraMap F (K v)
  letI inst (v : ↥places) : IsUltrametricDist (K v) :=
    valuedCompletion_ultra _ (pNorm_nonarch prime _ Fact.out (mem v))
  have hnorm (v) : ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹ := by
    unfold embed K
    rw [norm_valuedCompletion]
    exact pNorm_prime prime _ Fact.out (mem v)
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces raw sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero K embed (fun v => integral_norm_le_one (embed v)) ?_ hnorm weight original hA H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx (fun v => denseRange_valuedCompletion _)
    (fun v x y => IsUltrametricDist.norm_add_le_max x y) ?_ ?_ coeff fit
  · intro v z hz
    unfold embed K
    rw [norm_valuedCompletion]
    exact pNorm_unit prime _ Fact.out (mem v) z (by rwa [placeEq])
  · intro v x hx
    rw [← placeEq v]
    refine nodeRing_hr (primePlace v) (embed v) ?_ x hx
    intro y hy
    unfold embed K at hy
    rw [norm_valuedCompletion] at hy
    exact (pNorm_le_one_iff prime _ Fact.out (mem v) y).mp hy
  · intro v
    have h := jointBits prime (embed v) (hnorm v) (bits := q) (m := (q : ℝ)) le_rfl
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), map_pow, norm_pow]
    rw [inv_pow] at h
    have hz : ‖embed v (2 : F)‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (embed v).injective).mpr (by norm_num))
    simpa only [inv_inv] using inv_anti₀ (by positivity) h

#print axioms secondCompletionN6
end Q484.Unnumbered20
