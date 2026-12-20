import Q484.SingleCrystal.FixedRawWave
open Q484.General Q484.Compression Q484.Upper
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
def WaveData {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len : ℕ} (t m q : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (places : Finset (Ideal (𝓞 F))) (P radius β C D ε : ℝ)

    {X Z : Type} [Fintype X] [DecidableEq X]
    (letters : Ideal (𝓞 F) → Z → Matrix X X (MvPolynomial V F))
    (raw : Z → Matrix X X F) (y : ℝ)
    (digitsOf : Fin (rows*len) × Bool → ℤ → List Z)
    (shift : Fin (rows*len) × Bool → ℕ → ℤ)
    (weights : Fin (rows*len) × Bool → ℕ → F) (corr : Fin (rows*len) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint H rows N len) X F)
    (input : Matrix X (sliceEndpoint H rows N len) F)
    (_L : L) (k₀ d₀ : ℕ) (receiving : Prop) : Prop :=
    ∀ target : Prop, (∀ [Algebra Base F] (same : places = primesOverFinset place (𝓞 F)),
    let p := k₀*(3*2^k₀)
    let d := (rows*len+2)*(p*d₀)
    let indices := waveIndices y
    let digits := fun r j => digitsOf r (shift r j)
    let s := primesOverFinset place (𝓞 F)
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    let endpoint := Matrix.of fun (ab : sliceWords rows len × sliceEndpoint H rows N len) (j : sliceEndpoint H rows N len) => sliceK (rawOps raw digits weights corr indices) word out input (ab.1,ab.2,j)
    let term := fun (v : Ideal (𝓞 F)) => (sliceMatrix (rawPoly (letters v) digits weights corr indices) word (out.map MvPolynomial.C) (input.map MvPolynomial.C))
    ∀ (x : ∀ v, V → K v) (weightBound letterBound δ : ℝ) (hW : 1 ≤ weightBound) (hD : 1 ≤ letterBound) (hδ : 0 ≤ δ)
    (hwgt : ∀ v r j, j ∈ indices → ‖σ v (weights r j)‖ ≤ weightBound)
    (hcorr : ∀ v r i j, ‖σ v (corr r i j)‖ ≤ weightBound * letterBound^(p+1))
    (ho : ∀ v i j, ‖σ v (out i j)‖ ≤ weightBound * letterBound^(p+1))
    (hi : ∀ v i j, ‖σ v (input i j)‖ ≤ weightBound * letterBound^(p+1))
    (hraw : ∀ v z i j, ‖σ v (raw z i j)‖ ≤ letterBound)
    (hop : receiving → ∀ v z i j, localPair letterBound δ (σ v (raw z i j))
        (eval (x v) (MvPolynomial.map (σ v) (letters v.val z i j))))
    (herr : weightBound*(δ*letterBound^p) ≤ (2:ℝ)^(-30*P) * (weightBound*letterBound^(p+1))),
    let B := (weightBound * letterBound^(p+1))^(rows*len+2)
    ∀
    (localPrice : ℝ)
    (charge : ℝ)
    (hcst : (2 : ℝ)^localPrice * (B * B ^ t) ≤ (2 : ℝ) ^ charge)
    (hq : charge + q ≤ 30 * P)
    (ht : 0 < t) (cost : ℝ) (hp' : 0 < P) (hr : 2 ≤ radius)
    (hsmall : radius ^ (-C) * (finrank ℚ L : ℝ) < 2) (hprice : cost ≤ P * radius ^ (β - 1))
    (fw : Q484.Local.complexBallApproximation F)
    {k e : ℕ} {bound : ℝ} (hm : 0 < m) (hL : bound ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ bound * ((m ^ k : ℕ) : ℝ) ^ e)
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥),
    let W := fun (v : Ideal (𝓞 F)) (i : V → Fin (t*d+1)) => (term v).map (eval (fun a => ((i a).val : F)))
    ∀
    (clears : ∀ v ∈ s, ∀ i u j, IdealClears G (W v i u j))
    (hbudget : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (w : ℕ) (size : ℝ) (hsz : 1 ≤ size) (hrank : (finrank ℚ F : ℝ) ≤ 2^size)
    (hw : Fintype.card (sliceData H rows N len) ≤ 2^w)
    (hbits : 3 * ((rows*len : ℕ) : ℝ) + 2 * w ≤ size)
    (hX : ∀ v ∈ s, ∀ i (τ : F →ₐ[ℚ] ℂ), ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len => τ (W v i ab.1 ab.2))‖ + 1 ≤ 2^size)
    (heps : ε ≤ (2:ℝ)^(-(P * radius^D)))
    (hcost : size + 3 * t * size ≤ P * radius^(β-1))
    (hloc : 0 ≤ localPrice)
    (den : 𝓞 F) (hden : den ≠ 0)
    (hint : ∀ i j, IsIntegral ℤ (algebraMap (𝓞 F) F den * endpoint i j))
    (hgain : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) + q -
      (localPrice / Real.logb 2 prime - 1) * Real.logb 2 (Ideal.absNorm place : ℝ) / (finrank ℚ Base : ℝ) +
      (t : ℝ) * (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
        (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))

    (hqpos : 0 < q), target) → target

set_option maxHeartbeats 9000000 in
theorem WaveData.site {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len : ℕ} (t m q : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (places : Finset (Ideal (𝓞 F))) (P radius β C D ε : ℝ)


    {X Z : Type} [Fintype X] [DecidableEq X]
    (letters : Ideal (𝓞 F) → Z → Matrix X X (MvPolynomial V F))
    (raw : Z → Matrix X X F) {k₀ m₂ : ℕ} (y : ℝ)
    (encode : Fin (rows*len) × Bool → ((Fin k₀ → ℤ) ⊕ Finset (Fin k₀)) → Z)
    (digitsOf : Fin (rows*len) × Bool → ℤ → List Z)
    (shift : Fin (rows*len) × Bool → ℕ → ℤ)
    (hrep : ∀ r z, |z| ≤ (2 : ℤ)^(waveBit r) * ⌊y^3/2⌋₊ →
      ∃ d : Fin k₀ → ℤ, digitsOf r z = (digitLetters m₂ d).map (encode r))
    (hshift : ∀ r j, j ∈ waveIndices y → |shift r j| ≤ (2 : ℤ)^(waveBit r) * ⌊y^3/2⌋₊)
    (weights : Fin (rows*len) × Bool → ℕ → F) (corr : Fin (rows*len) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint H rows N len) X F)
    (input : Matrix X (sliceEndpoint H rows N len) F)
    (d₀ : ℕ)
    (hdeg : ∀ v ∈ places, ∀ z i j, (letters v z i j).totalDegree ≤ d₀)
    (ii : L) (σ₀ : F →ₐ[ℚ] ℂ) (receiving : Prop)
    (data : WaveData prime place t m q places P radius β C D ε letters raw y digitsOf shift weights corr out input ii k₀ d₀ receiving) :
    let p := k₀*(3*2^k₀)
    let d := (rows*len+2)*(p*d₀)
    let indices := waveIndices y
    let digits := fun r j => digitsOf r (shift r j)
    let endpoint := Matrix.of fun (ab : sliceWords rows len × sliceEndpoint H rows N len) (j : sliceEndpoint H rows N len) => sliceK (rawOps raw digits weights corr indices) word out input (ab.1,ab.2,j)
    let term := fun (v : Ideal (𝓞 F)) => (sliceMatrix (rawPoly (letters v) digits weights corr indices) word (out.map MvPolynomial.C) (input.map MvPolynomial.C))
    FixedRawSite prime place t m q places P radius β C D ε endpoint term d ii σ₀ receiving := by
  intro p d indices digits endpoint term
  apply data
  intro alg same p' d' indices' digits' s K σ endpoint' term' x weightBound letterBound δ hW hD hδ hwgt hcorr ho hi hraw hop herr B
  intro localPrice charge hcst hq ht cost hp' hr hsmall hprice fw k e bound hm hL hfield G hG W clears hbudget w size hsz hrank hw hbits hX heps hcost hloc den hden hint hgain hqpos
  have h := FixedRawSite.of_wave prime place t m q places P radius β C D ε same letters raw y encode digitsOf shift hrep hshift weights corr out input 1 d₀ hdeg ii σ₀ receiving x weightBound letterBound δ hW hD hδ hwgt hcorr ho hi hraw hop (by intro _ v; simp; positivity) herr localPrice charge hcst hq ht cost hp' hr hsmall hprice fw (k := k) (e := e) hm hL hfield G hG
  have eq : (fun v => (term v).map (fun u : MvPolynomial V F => MvPolynomial.C (algebraMap (𝓞 F) F 1) * u)) = term := by
    funext v
    ext i j : 1
    simp
  dsimp only at h
  simp only [map_one,one_mul,Matrix.map_id] at h
  exact h clears hbudget w size hsz hrank hw hbits hX heps hcost hloc den hden hint hgain hqpos
#print axioms WaveData.site
end Q484.SingleCrystal
