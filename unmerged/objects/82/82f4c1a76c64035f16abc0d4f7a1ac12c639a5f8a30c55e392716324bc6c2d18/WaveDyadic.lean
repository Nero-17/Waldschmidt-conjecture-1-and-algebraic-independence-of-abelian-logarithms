import Q484.SingleCrystal.WaveData
import Q484.Tensor.JointBits
import Q484.Tensor.SliceShiftPair
open Q484.General Q484.Compression Q484.Upper
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
theorem WaveData.of_dyadic {Base : Type} [Field Base] [NumberField Base]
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
    (_L : L) (k₀ d₀ : ℕ) (receiving : Prop)
    (bits : ℕ)
    (hwden : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (weights t k))
    (hcden : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (corr t i j))
    (hoden : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hiden : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    [Algebra Base F] (same : places = primesOverFinset place (𝓞 F)) :
    let p := k₀*(3*2^k₀)
    let d := (rows*len+2)*(p*d₀)
    let indices := waveIndices y
    let digits := fun r j => digitsOf r (shift r j)
    let s := primesOverFinset place (𝓞 F)
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    let endpoint := Matrix.of fun (ab : sliceWords rows len × sliceEndpoint H rows N len) (j : sliceEndpoint H rows N len) => sliceK (rawOps raw digits weights corr indices) word out input (ab.1,ab.2,j)
    let term := fun (v : Ideal (𝓞 F)) => (sliceMatrix (rawPoly (letters v) digits weights corr indices) word (out.map MvPolynomial.C) (input.map MvPolynomial.C))
    let weightBound := (2 : ℝ)^bits
    ∀ (x : ∀ v, V → K v) (letterBound : ℝ) (hD : weightBound ≤ letterBound)
    (hraw : ∀ v z i j, ‖σ v (raw z i j)‖ ≤ letterBound)
    (hop : receiving → ∀ v z i j, localPair letterBound ((2:ℝ)^(-40*P)) (σ v (raw z i j))
        (eval (x v) (MvPolynomial.map (σ v) (letters v.val z i j)))),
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

    (hqpos : 0 < q),
    WaveData prime place t m q places P radius β C D ε letters raw y digitsOf shift weights corr out input _L k₀ d₀ receiving := by
  intro p d indices digits s K σ endpoint term weightBound x letterBound hD hraw hop B
  intro localPrice charge hcst hq ht cost hp' hr hsmall hprice fw k e bound hm hL hfield G hG W clears hbudget w size hsz hrank hw hbits hX heps hcost hloc den hden hint hgain hqpos
  have hW : 1 ≤ weightBound := one_le_pow₀ (by norm_num)
  have hd := hW.trans hD
  have hbits' (v : ↥s) : (‖σ v (2:F)‖⁻¹)^bits ≤ weightBound := by
    simpa only [Real.rpow_natCast] using jointBits prime (σ v) (receive_norm F prime place v)
      (le_refl (bits : ℝ)) (bits := bits)
  have simple (v : ↥s) (a : F)
      (ha : IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) a) : ‖σ v a‖ ≤ weightBound :=
    rounded_scalar (σ v) (rounded_integral (σ v)) (rounded_denominator (σ v) bits (hbits' v)) ha
  have le : weightBound ≤ weightBound * letterBound^(p+1) :=
    le_mul_of_one_le_right (zero_le_one.trans hW) (one_le_pow₀ hd)
  intro target build
  refine build same x weightBound letterBound ((2:ℝ)^(-40*P)) hW hd (by positivity)
    (fun v r j _ => simple v _ (hwden r j)) ?_
    (fun v i j => (simple v _ (hoden i j)).trans le) (fun v i j => (simple v _ (hiden i j)).trans le)
    hraw hop ?_ localPrice charge hcst hq ht cost hp' hr hsmall hprice fw hm hL hfield G hG
    clears hbudget w size hsz hrank hw hbits hX heps hcost hloc den hden hint hgain hqpos
  · intro v r i j
    exact (sliceCorrectionBound (σ v) bits (hbits' v) (hcden r i j)).trans
      (mul_le_mul_of_nonneg_left (hD.trans (le_self_pow₀ hd (by omega))) (zero_le_one.trans hW))
  · rw [mul_left_comm weightBound]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by omega)) (zero_le_one.trans hW))
      (by positivity) (by positivity)
#print axioms WaveData.of_dyadic
end Q484.SingleCrystal
