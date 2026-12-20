import Q484.Unnumbered20.SecondCompletionN6
import Q484.Unnumbered20.SecondCanonicalN6
import Q484.ExtensionsFull.GridFit
import Q484.Spectral.N6CanonicalExtension
import Q484.Unnumbered20.SecondSamplesN6
import Q484.Spectral.N6SharedBoundary
import Q484.HeightFull.N6PlanePullback
import Q484.Unnumbered20.SecondSymbolsN6
import Q484.Unnumbered20.SecondSampleHeightN6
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
theorem secondCompletedGridN6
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
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖),
    let primePlace : ↥places → HeightOneSpectrum (𝓞 F) := fun v =>
      ⟨v.val, (hplaces v.val v.property).isPrime, nonzero v.val v.property⟩
    let mem : ∀ v, (prime : 𝓞 F) ∈ (primePlace v).asIdeal :=
      fun v => @second_mem_prime F _ _ prime v.val (hover v.val v.property)
    let K := fun v => ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v))
    let embed := fun v => algebraMap F (K v)
    ∀ (V : Type) [Fintype V] [DecidableEq V] (size d : ℕ)
    (enum : L ≃ (V → Fin size)) (hsz : t*d < size)
    (grid : ↥places → V → Fin size → ℤ)
    (inj : ∀ v a, Function.Injective (grid v a))
    (x : ∀ v, V → K v)
    (p : ↥places → Row m ℓ → Col n m N ℓ → MvPolynomial V F)
    (degree : ∀ v r c, (p v r c).totalDegree ≤ d)
    (nodes : ∀ v j r c, readMatrix (sample v.val j) (r,c) =
      MvPolynomial.eval (fun a => (grid v a (enum j a) : F)) (p v r c))
    (bound δ : ↥places → ℝ)
    (hb : ∀ v, 1 ≤ bound v) (hd : ∀ v, 0 ≤ δ v) (hle : ∀ v, δ v ≤ bound v)
    (cost : ∀ v, δ v * (bound v)^t ≤ (2 : ℝ)^(-scale))
    (entry : ∀ v r c, ‖embed v (original r c)‖ ≤ bound v)
    (localFit : ∀ v r c, ‖embed v (original r c) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (p v r c))‖ ≤ δ v), False := by
  obtain ⟨C,β,hβ,run⟩ := secondCompletionN6 paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero weight original H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx primePlace mem K embed V fV dV size d enum hsz grid inj x p degree nodes
    bound δ hb hd hle cost entry localFit
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces (fun j => ∏ k, original (j.1 k) (j.2 k)) sample den den_ne den_clear
    arch den_bound exponent higher model hdim hdims nonzero weight original
    (fun _ => rfl) H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne X hX Z hZ approx primePlace (fun _ => rfl) mem (fun v j => gridCoeff (embed v) (grid v) (x v) (enum j)) ?_
  intro v j
  letI : IsUltrametricDist (K v) :=
    valuedCompletion_ultra _ (pNorm_nonarch prime _ Fact.out (mem v))
  have fit := gridFit (embed v) (fun x y => IsUltrametricDist.norm_add_le_max x y) (grid v) (inj v) hsz (x v)
    (fun k => p v (j.1 k) (j.2 k)) (fun k => degree v _ _)
    (fun k => original (j.1 k) (j.2 k)) (hb v) (hd v) (hle v)
    (fun k => entry v _ _) (fun k => localFit v _ _)
  rw [← Equiv.sum_comp enum] at fit
  simp only [nodes]
  exact fit.trans (cost v)

#print axioms secondCompletedGridN6
end Q484.Unnumbered20
