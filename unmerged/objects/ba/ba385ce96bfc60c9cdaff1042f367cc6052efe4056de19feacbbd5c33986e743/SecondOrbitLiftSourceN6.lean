import Q484.Unnumbered20.SecondOrbitSourceN6
import Q484.Unnumbered20.SecondOrbitLiftN6
import Q484.Unnumbered20.SecondOrbitGridN6
import Q484.ExtensionsFull.WaveReceive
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
section
open MvPolynomial
theorem secondOrbitLiftLetterN6 {K V I T Ξ : Type} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I]
    (J : V → Type) [∀ v, Fintype (J v)] (F : V → Type)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)] [∀ v, IsUltrametricDist (F v)]
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P disc : ℝ)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (realLetters : Ξ → Matrix I I K) (q : Ξ)
    (original : ∀ v, Matrix I I (F v)) (correction : V → Matrix I I K)
    (shift : V → Matrix I I (MvPolynomial T K)) (x : ∀ v, T → F v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size)
    (hl : ∀ v i j, ‖algebraMap K (F v) (realLetters q i j)‖ ≤ size)
    (ht : ∀ v i j, ‖(original v -
      ((shift v).map (MvPolynomial.map (algebraMap K (F v)))).map (eval (x v))) i j‖ ≤
      (2 : ℝ) ^ (-40 * P))
    (E : ∀ v, Matrix I I (F v))
    (he : ∀ v, E v = (realLetters q).map (algebraMap K (F v)) - original v +
      ((shift v).map (MvPolynomial.map (algebraMap K (F v)))).map (eval (x v)) *
      (1 - (correction v).map (algebraMap K (F v))))
    (A : ∀ v, Matrix I (J v) (F v)) (B : ∀ v, Matrix (J v) I (F v))
    (factor : ∀ v, E v = A v * B v) (dim : ∀ v, Fintype.card (J v) ≤ (E v).rank)
    (ha : ∀ v i k, ‖A v i k‖ ≤ (2 : ℝ) ^ H)
    (hb : ∀ v k j, ‖B v k j‖ ≤ (2 : ℝ) ^ H) :
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (NumberField.RingOfIntegers K),
        l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) →
    ∃ lift : V → Matrix I I K, ∀ v : V,
      let letter := shift v * (correction v).map C + (lift v).map C
      (∀ i j, ‖algebraMap K (F v) (realLetters q i j)‖ ≤ size) ∧
      ∀ i j, ‖algebraMap K (F v) (realLetters q i j) -
        eval (x v) (MvPolynomial.map (algebraMap K (F v)) (letter i j))‖ ≤
        (2 : ℝ) ^ (-40 * P) := by
  intro L e u fw
  obtain ⟨lift, _, _, _, _, _, _, h⟩ := secondOrbitLiftN6 J F p H P disc w hw prime compatible
    realLetters q original correction shift x size hs hl ht E he A B factor dim ha hb fw
  exact ⟨lift, fun v => (h v).2⟩

#print axioms secondOrbitLiftLetterN6
end

theorem secondOrbitLiftSourceN6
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
    (V : Type) [Fintype V] [DecidableEq V] (size d len : ℕ)
    (enum : L ≃ (V → Fin size)) (hsz : t*((m*ℓ+2)*(len*d)) < size)
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (inj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (J : Type) [Fintype J] [DecidableEq J]
    (Ξ : Type) (y : ℝ) (offset : Fin (m*ℓ) × Bool → ℕ → ℤ)
    (w : Fin (m*ℓ) × Bool → ℕ → F) (c : Fin (m*ℓ) × Bool → Matrix J J F)
    (realLetters : Ξ → Matrix J J F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix J J (MvPolynomial V F))
    (digitsOf : Fin (m*ℓ) × Bool → ℤ → List Ξ)
    (out : Matrix (sliceEndpoint n m N ℓ) J F) (input : Matrix J (sliceEndpoint n m N ℓ) F)
    (hlen : ∀ a k, k ∈ waveIndices y → (digitsOf a (offset a k)).length ≤ len)
    (degree : ∀ v ∈ places, ∀ a k, k ∈ waveIndices y → ∀ q ∈ digitsOf a (offset a k), ∀ i j,
      (letters v q i j).totalDegree ≤ d),
    let ops := fun a => (∑ k ∈ waveIndices y, w a k • ((digitsOf a (offset a k)).map realLetters).prod) + c a
    let shift := fun v a => (∑ k ∈ waveIndices y, (MvPolynomial.C (w a k) : MvPolynomial V F) •
      ((digitsOf a (offset a k)).map (letters v)).prod) + (c a).map MvPolynomial.C
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    let poly := fun v => sliceMatrix (shift v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let sample := fun v (j : L) => (poly v).map (MvPolynomial.eval (fun a => (grid v a (enum j a) : F)))
    ∀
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
    ∀ (x : ∀ v, V → K v)
    (R₁ W C₀ B₀ err : ↥places → ℝ)
    (hH₁ : ∀ v, 1 ≤ R₁ v) (hW : ∀ v, 0 ≤ W v) (hC₀ : ∀ v, 1 ≤ C₀ v)
    (hB₀ : ∀ v, 1 ≤ B₀ v) (hd : ∀ v, 0 ≤ err v) (hd₁ : ∀ v, err v ≤ 1)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ R₁ v) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ R₁ v)
    (hw : ∀ v a k, ‖embed v (w a k)‖ ≤ W v) (hc : ∀ v a i j, ‖embed v (c a i j)‖ ≤ C₀ v)
    (P b : ℝ) (hb : ∀ v, b ≤ B₀ v) (he : ∀ v, (2 : ℝ) ^ (-40 * P) ≤ err v)
    (raw : Ξ → ↥places → Matrix J J (MvPolynomial V F))
    (corr : Ξ → ↥places → Matrix J J F)
    (joint : ∀ q, (∃ a k, k ∈ waveIndices y ∧ q ∈ digitsOf a (offset a k)) →
      ∃ lift : ↥places → Matrix J J F, ∀ v : ↥places,
        letters v.val q = raw q v * (corr q v).map MvPolynomial.C + (lift v).map MvPolynomial.C ∧
        (∀ i j, ‖embed v (realLetters q i j)‖ ≤ b) ∧
        ∀ i j, ‖embed v (realLetters q i j) - MvPolynomial.eval (x v)
          (MvPolynomial.map (embed v)
            ((raw q v * (corr q v).map MvPolynomial.C + (lift v).map MvPolynomial.C : Matrix J J (MvPolynomial V F)) i j))‖ ≤
              (2 : ℝ) ^ (-40 * P)),
    let R₂ := fun v => max (W v * B₀ v ^ len) (C₀ v)
    let δ := fun v => W v * (err v * B₀ v ^ len)
    ∀ (loss : ∀ v, δ v ≤ 1)
    (hbudget : ∀ v, R₁ v * (δ v * R₂ v ^ (m*ℓ) * R₁ v) *
      (R₁ v * (R₂ v ^ (m*ℓ) * R₁ v)) ^ t ≤ (2:ℝ)^(-scale)), False := by
  obtain ⟨C,β,hβ,run⟩ := secondOrbitSourceN6 paper hk ha power e fieldBound E countBound hE prime E₀
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces V fV dV size d len enum hsz grid inj J fJ dJ Ξ y offset w c realLetters letters digitsOf out input hlen degree ops shift original poly sample den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero weight H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx primePlace mem K embed x R₁ W C₀ B₀ err hH₁ hW hC₀ hB₀ hd hd₁ ho hi hw hc P b hb he raw corr joint R₂ δ loss hbudget

  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces V size d len enum hsz grid inj J Ξ y offset w c realLetters letters
    digitsOf out input hlen degree den den_ne den_clear arch den_bound exponent higher model hdim hdims
    nonzero weight H₀ origDen hneDen clear origHeight hH hOrig σ₀ hne
    X hX Z hZ approx x R₁ W C₀ B₀ err hH₁ hW hC₀ hB₀ hd hd₁ ho hi hw hc ?_ ?_ loss hbudget
  · intro v a k hk q hq i j
    obtain ⟨lift, h⟩ := joint q ⟨a,k,hk,hq⟩
    exact ((h v).2.1 i j).trans (hb v)
  · intro v a k hk q hq i j
    obtain ⟨lift, h⟩ := joint q ⟨a,k,hk,hq⟩
    rw [(h v).1]
    exact ((h v).2.2 i j).trans (he v)

#print axioms secondOrbitLiftSourceN6
end Q484.Unnumbered20
