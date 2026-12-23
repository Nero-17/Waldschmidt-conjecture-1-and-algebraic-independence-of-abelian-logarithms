import N4FiniteSampleStage
import N4CommonRegisterWidths
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
open IsDedekindDomain

/-- The exponent is uniform in the stage and the samples. Each finite place
uses its own completion and each sample retains its own denominator. -/
theorem n4VariableSampleCompletion
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ) :
    ∃ C : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L : Type} [Field F] [NumberField F] [Fintype L] (core volume₀ ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (hcore : 0 < core)
    (hwidth : ρ ≤ ⌊(volume₀:ℝ)*core*((stage : ℝ)^500)⁻¹⌋₊)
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
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → L → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (model : ∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ), ∃ a b : ℕ,
      0 < a ∧ 0 < b ∧ volume₀ ≤ a*b ∧
      logb 2 ((a:ℝ)*b*core) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) +
        1/(stage:ℝ)^205 ∧
      1000*logb 2 stage ≤ ((m*ℓ:ℕ):ℝ)-logb 2 a-2*logb 2 core ∧ stage^1000 ≤ b ∧
      RegisterModel (Fin core) (Fin b) n m N ℓ a digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ δ))) ((sample v j).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (H₀ : ℝ)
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
    (fit : ∀ v, let ev := algebraMap F (ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)));
      ‖(fun j : (Fin t → Row m ℓ) × (Fin t → Col n m N ℓ) =>
        (∏ k, ev (original (j.1 k) (j.2 k))) -
        ∑ l, coeff v l * ∏ k, ev (readMatrix (sample v.val l) (j.1 k,j.2 k)))‖ ≤
          (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨C,δ,hδ,run⟩ :=
    n4FiniteSampleStage paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,δ,hδ,?_⟩
  filter_upwards [run] with i source
  intro stage t digits B u F L fF nf fL core volume₀ ρ m n N ℓ hs hu ext priced flat
    hcore hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces sample den den_ne den_clear arch den_bound model hdim hdims
    nonzero weight original H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx primePlace placeEq mem coeff fit
  have huNat : 40 ≤ stage := by exact_mod_cast hu
  have hB : 2 / (2:ℝ)^digits ≤ B := by
    have pos : 0 < digits := by unfold digits; positivity
    have two : (2:ℝ) ≤ 2^digits :=
      (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) pos)
    exact (div_le_one_of_le₀ two (by positivity)).trans
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  let family := fun z : ↥places × L × (F →ₐ[ℚ] ℂ) =>
    (sample z.1.val z.2.1).map z.2.2
  obtain ⟨A,R,_,_,_,_,_,sizes,legal,common,_⟩ :=
    Q484.Signed.n4CommonRegisterWidths (h:=n) (m:=m) (N:=N) (s:=ℓ)
      (H₀:=core) (digits:=digits) (width:=ρ) (u:=stage) (volume₀:=volume₀)
      (steps:=m*ℓ) (d:=Fintype.card (sliceData n m N ℓ)) (cap:=B)
      (budget:=budget) (tol:=(2:ℝ)^(-(scale * radius ^ δ)))
      family huNat hcore hB (zero_le_one.trans hC) hdim hdims hwidth
      (fun z => model z.1.val z.1.property z.2.1 z.2.2)
  refine source (F:=F) (L:=L) (I:=Fin R) (H:=Fin core) A ρ m n N ℓ hs hu ext priced flat
    ?_ ?_ hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces sample den den_ne den_clear arch den_bound ?_ hdim hdims
    nonzero weight original H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx primePlace placeEq mem coeff fit
  · simpa only [Fintype.card_fin] using sizes
  · simpa only [Fintype.card_fin] using legal
  · exact fun v hv j σ => common (⟨v,hv⟩,j,σ)

#print axioms n4VariableSampleCompletion
end Q484.Unnumbered20
