import Q484.Unnumbered20.SecondOrbitSourceN6
import Q484.Unnumbered20.OriginalArithmeticN6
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
theorem secondOrbitArithmeticN6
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
    (R G : Ideal (𝓞 F)) (P : Ideal (𝓞 F) → Ideal (𝓞 F))
    (hR : R ≠ ⊥) (hG : G ≠ ⊥) (hP : ∀ v ∈ places, P v ≠ ⊥)
    (dw : ∀ t k, IdealClears R (w t k)) (dc : ∀ t i j, IdealClears (R^2) (c t i j))
    (do₀ : ∀ i j, IdealClears R (out i j)) (di : ∀ i j, IdealClears R (input i j))
    (dg : ∀ t k, k ∈ waveIndices y → ∀ q ∈ digitsOf t (offset t k), ∀ i j,
      IdealClears G (realLetters q i j))
    (dp : ∀ v ∈ places, ∀ t k, k ∈ waveIndices y → ∀ q ∈ digitsOf t (offset t k), ∀ i j e,
      IdealClears (P v) ((letters v q i j).coeff e))
    (Wₐ Cₐ Dₐ Mₐ Mₚ gridBound : ℝ)
    (hwₐ : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, ‖τ (w t k)‖ ≤ Wₐ)
    (hcₐ : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t i j, ‖τ (c t i j)‖ ≤ Cₐ)
    (hoₐ : ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (out i j)‖ ≤ Dₐ)
    (hiₐ : ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (input i j)‖ ≤ Dₐ)
    (hgₐ : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, k ∈ waveIndices y → ∀ q ∈ digitsOf t (offset t k),
      ∀ i j, ‖τ (realLetters q i j)‖ ≤ Mₐ)
    (hpₐ : ∀ v ∈ places, ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, k ∈ waveIndices y →
      ∀ q ∈ digitsOf t (offset t k), ∀ i j, let p := letters v q i j
      ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ Mₚ)
    (hWₐ : 0 ≤ Wₐ) (hCₐ : 0 ≤ Cₐ) (hDₐ : 0 ≤ Dₐ) (hMₐ : 0 ≤ Mₐ) (hMₚ : 0 ≤ Mₚ)
    (hg : ∀ v ∈ places, ∀ z j, |(grid v z j : ℝ)| ≤ gridBound),
    let price := fun (T : Ideal (𝓞 F)) (bound : ℝ) =>
      (2 * normalizedLogNorm R + ((m*ℓ:ℕ):ℝ) * (2 * normalizedLogNorm R +
        normalizedLogNorm (T^len))) / Real.log 2 +
      Real.logb 2 (max 1 ((Fintype.card J : ℝ)^(m*ℓ+1) * Dₐ^2 *
        (((waveIndices y).card : ℝ) * (Wₐ * bound) + Cₐ)^(m*ℓ)))
    ∀ (rawCost : price G ((1 + (Fintype.card J : ℝ)*Mₐ)^len) ≤
        (seq i:ℝ) * smoothR (seq i)^E₀)
    (gridCost : ∀ v ∈ places, price (P v) ((1 + (Fintype.card J : ℝ)*Mₚ)^len *
        (max 1 gridBound)^(len*d)) ≤ height)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))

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
    (hm : ∀ v a k, k ∈ waveIndices y → ∀ q ∈ digitsOf a (offset a k), ∀ i j,
      ‖embed v (realLetters q i j)‖ ≤ B₀ v)
    (heval : ∀ v a k, k ∈ waveIndices y → ∀ q ∈ digitsOf a (offset a k), ∀ i j,
      ‖embed v (realLetters q i j) - MvPolynomial.eval (x v)
        (MvPolynomial.map (embed v) (letters v.val q i j))‖ ≤ err v),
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
    fw imag himag hplaces V fV dV size d len enum hsz grid inj J fJ dJ Ξ y offset w c realLetters letters
    digitsOf out input hlen degree ops shift original poly sample R G P hR hG hP dw dc do₀ di dg dp
    Wₐ Cₐ Dₐ Mₐ Mₚ gridBound hwₐ hcₐ hoₐ hiₐ hgₐ hpₐ hWₐ hCₐ hDₐ hMₐ hMₚ hg price rawCost gridCost
    exponent higher model hdim hdims nonzero weight σ₀ hne X hX Z hZ approx
  have raw := originalArithmeticN6 y offset w c realLetters digitsOf out input R G hR hG
    dw dc do₀ di dg hwₐ hcₐ hoₐ hiₐ hlen hgₐ hWₐ hCₐ hDₐ hMₐ
  have gridAt (v) (hv : v ∈ places) (j : L) :=
    gridArithmetic (L := len) (d := d) (M := Mₚ) (gridBound := gridBound)
      y offset w c (letters v) digitsOf out input R (P v) hR (hP v hv) dw dc do₀ di (dp v hv)
      hwₐ hcₐ hoₐ hiₐ hlen (fun τ t k hk l hl r s =>
        ⟨degree v hv t k hk l hl r s,hpₐ v hv τ t k hk l hl r s⟩)
      hWₐ hCₐ hDₐ hMₚ (fun z => grid v z (enum j z)) (fun z => hg v hv z _)
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces V size d len enum hsz grid inj J Ξ y offset w c realLetters letters
    digitsOf out input hlen degree
    (fun v _ => R * ((R^2 * (P v)^len)^(m*ℓ) * R))
    (fun v hv j => (gridAt v hv j).1)
    (fun v hv j => (gridAt v hv j).2.2.1)
    (fun v hv j τ r s => ((gridAt v hv j).2.2.2 τ r s).trans (gridCost v hv))
    (fun v hv j => (gridAt v hv j).2.1.trans (gridCost v hv))
    exponent higher model hdim hdims nonzero weight
    (price G ((1 + (Fintype.card J : ℝ)*Mₐ)^len)) (R * ((R^2 * G^len)^(m*ℓ) * R))
    raw.1 (fun _ _ => raw.2.2.1 _ _) (fun τ _ _ => raw.2.2.2 τ _ _) raw.2.1 rawCost
    σ₀ hne X hX Z hZ approx
#print axioms secondOrbitArithmeticN6
end Q484.Unnumbered20
