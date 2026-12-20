import Q484.Unnumbered20.SecondIOBoundN7
import Q484.Unnumbered20.SecondLetterLocalN7
import Q484.Unnumbered20.SecondOrbitDefinedPricedN6
import Q484.ExtensionsFull.ReceiverBudget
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
theorem secondLiftJointN7
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (localExp : ℝ) :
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
    (raw : Ξ → ↥places → Matrix J J (MvPolynomial V F))
    (corr lift : Ξ → ↥places → Matrix J J F),
    let letters : Ideal (𝓞 F) → Ξ → Matrix J J (MvPolynomial V F) := fun v q =>
      if h : v ∈ places then raw q ⟨v,h⟩ * (corr q ⟨v,h⟩).map MvPolynomial.C +
        (lift q ⟨v,h⟩).map MvPolynomial.C else 0
    ∀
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
    let K₀ := (seq i:ℝ) * smoothR (seq i)^E
    let K₁ := scale * smoothR (seq i)^E
    ∀ (lengthBound : len ≤ stage) (count : m*ℓ ≤ stage)
    (baseDen : normalizedLogNorm R / Real.log 2 ≤ K₀)
    (rawDen : normalizedLogNorm G / Real.log 2 ≤ K₀)
    (polyDen : ∀ v ∈ places, normalizedLogNorm (P v) / Real.log 2 ≤ K₁)
    (waves : ((waveIndices y).card:ℝ) ≤ (2:ℝ)^K₀)
    (dim : (Fintype.card J:ℝ) ≤ (2:ℝ)^K₀)
    (weightArch : Wₐ ≤ (2:ℝ)^K₀) (constArch : Cₐ ≤ (2:ℝ)^K₀)
    (edgeArch : Dₐ ≤ (2:ℝ)^K₀) (rawArch : Mₐ ≤ (2:ℝ)^K₀)
    (polyArch : Mₚ ≤ (2:ℝ)^K₁)
    (nodeCost : (d:ℝ) * Real.logb 2 (max 1 gridBound) ≤ K₁)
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
    let localBound := (2:ℝ)^((seq i:ℝ)*smoothR (seq i)^localExp)
    ∀ (x : ∀ v, V → K v)
    (bits : ℕ) (dyadic : (2 : 𝓞 F)^bits ∈ R)
    (bitsBound : ((bits+bits:ℕ):ℝ) ≤ (seq i:ℝ)*smoothR (seq i)^localExp)
    (den : ↥places → 𝓞 F) (hden : ∀ v, den v ∈ G)
    (bound : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (den v))‖ * localBound)
    (orig : Ξ → ∀ v, Matrix J J (K v)),
    let sampled := fun q (v : ↥places) =>
      ((raw q v).map (MvPolynomial.map (embed v))).map (MvPolynomial.eval (x v))
    ∀ (tail : ∀ q, (∃ a k, k ∈ waveIndices y ∧ q ∈ digitsOf a (offset a k)) →
      ∀ v i j, ‖(orig q v - sampled q v) i j‖ ≤ (2 : ℝ) ^ (-40 * scale))
    (residual : ∀ q, (∃ a k, k ∈ waveIndices y ∧ q ∈ digitsOf a (offset a k)) →
      ∀ v i j, ‖((realLetters q).map (embed v) - orig q v +
        sampled q v * (1 - (corr q v).map (embed v)) - (lift q v).map (embed v)) i j‖ ≤
          (2 : ℝ) ^ (-40 * scale)), False := by
  obtain ⟨C,β,hβ,run⟩ := secondLetterLocalN7 paper hk ha power e fieldBound E countBound hE prime
  refine ⟨C,β,hβ,?_⟩
  filter_upwards [run,receiverBudget paper k ha localExp] with i source recv
  intro stage t digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf hl radius heqr
    fw imag himag hplaces V fV dV size d len enum hsz grid inj J fJ dJ Ξ y offset w c realLetters raw corr lift letters
    digitsOf out input hlen degree ops shift original poly sample R G P hR hG hP dw dc do₀ di dg dp
    Wₐ Cₐ Dₐ Mₐ Mₚ gridBound hwₐ hcₐ hoₐ hiₐ hgₐ hpₐ hWₐ hCₐ hDₐ hMₐ hMₚ hg K₀ K₁ lengthBound count baseDen rawDen polyDen waves dim weightArch constArch edgeArch rawArch polyArch nodeCost
    exponent higher model hdim hdims nonzero weight σ₀ hne X hX Z hZ approx
    primePlace mem K embed localBound x bits dyadic bitsBound den hden bound orig sampled tail residual
  letI inst (v : ↥places) : IsUltrametricDist (K v) :=
    valuedCompletion_ultra _ (pNorm_nonarch prime _ Fact.out (mem v))
  have hnorm (v) : ‖embed v (prime : F)‖ = (prime : ℝ)⁻¹ := by
    unfold embed K
    rw [norm_valuedCompletion]
    exact pNorm_prime prime _ Fact.out (mem v)
  have localEstimate (v : ↥places) (z : F) (hz : IdealClears (R^2) z) :
      ‖embed v z‖ ≤ localBound := by
    have hmem : (2 : 𝓞 F)^(bits+bits) ∈ R^2 := by
      rw [pow_add,sq]
      exact Ideal.mul_mem_mul dyadic dyadic
    obtain ⟨b,hb⟩ := hz _ hmem
    have h := integral_norm_le_one (embed v) b
    rw [← hb,map_mul,map_pow,map_ofNat,map_pow,norm_mul,norm_pow] at h
    have hb' := jointBits prime (embed v) (hnorm v) (bits := bits+bits)
      (m := (seq i:ℝ)*smoothR (seq i)^localExp) bitsBound
    rw [inv_pow] at hb'
    have hn : ‖embed v (2 : F)‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero_iff _ (embed v).injective).mpr (by norm_num))
    calc
      _ ≤ (‖embed v (2 : F)‖^(bits+bits))⁻¹ := by
        rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
        exact h
      _ ≤ localBound := hb'
  have sub : R^2 ≤ R := by rw [sq]; exact Ideal.mul_le_left
  have hstage : 1 ≤ stage := Nat.le_trans hs count
  obtain ⟨hlocal,hδ,hδ₁,_,loss,hbudget⟩ := recv len (m*ℓ) hstage lengthBound count
  have hp : 0 ≤ precision a (seq i) (D i) := by unfold precision; positivity
  have herr : (2:ℝ)^(-40*scale) ≤ (2:ℝ)^(-30*precision a (seq i) (D i)) := by
    rw [scaleEq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu ext priced flat
    sizes hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl radius heqr
    fw imag himag hplaces V size d len enum hsz grid inj J Ξ y offset w c realLetters raw corr lift
    digitsOf out input hlen degree R G P hR hG hP dw dc do₀ di dg dp
    Wₐ Cₐ Dₐ Mₐ Mₚ gridBound hwₐ hcₐ hoₐ hiₐ hgₐ hpₐ hWₐ hCₐ hDₐ hMₐ hMₚ hg
    lengthBound count baseDen rawDen polyDen waves dim weightArch constArch edgeArch rawArch polyArch nodeCost
    exponent higher model hdim hdims nonzero weight σ₀ hne X hX Z hZ approx
    x (fun _ => localBound) (fun _ => localBound) (fun _ => localBound) (fun _ => localBound)
    (fun _ => (2:ℝ)^(-30*precision a (seq i) (D i))) (fun _ => hlocal) (fun _ => zero_le_one.trans hlocal)
    (fun _ => hlocal) (fun _ => hlocal) (fun _ => hδ)
    (fun _ => hδ₁)
    (fun v i j => localEstimate v _ ((do₀ i j).restrict sub))
    (fun v i j => localEstimate v _ ((di i j).restrict sub))
    (fun v i j => localEstimate v _ ((dw i j).restrict sub))
    (fun v i j k => localEstimate v _ (dc i j k)) scale localBound
    (fun _ => le_rfl) (fun _ => herr) den hden bound orig tail residual (fun _ => loss)
    (fun _ => hbudget.trans_eq (congrArg (fun z : ℝ => (2:ℝ)^(-z)) scaleEq.symm))
#print axioms secondLiftJointN7
end Q484.Unnumbered20

