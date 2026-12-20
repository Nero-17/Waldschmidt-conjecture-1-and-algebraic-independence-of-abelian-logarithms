import Q484.SingleCrystal.RawSite
import Q484.SingleCrystal.PlacePrice
import Q484.SingleCrystal.ModelRawWords
import Q484.Quant.DiscEmbedding
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
def FixedRawSite {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len : ℕ} (t m q : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (places : Finset (Ideal (𝓞 F))) (P radius β C D ε : ℝ)
    (endpoint : SliceArray H rows N len F)
    (term : Ideal (𝓞 F) → SliceArray H rows N len (MvPolynomial V F))
    (d : ℕ) (ii : L) (σ₀ : F →ₐ[ℚ] ℂ) (receiving : Prop) : Prop :=
  ∀ target : Prop, (∀ [Algebra Base F]
    (same : places = primesOverFinset place (𝓞 F)),
    let s := primesOverFinset place (𝓞 F)
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    ∀ (deg : ∀ v ∈ s, ∀ i j, (term v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (B : ↥s → ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B v)
    (he : receiving → ∀ v i j, ‖σ v (endpoint i j) - eval (x v)
        (MvPolynomial.map (σ v) (term v.val i j))‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
    (localPrice : ℝ)
    (charge : ↥s → ℝ)
    (hcst : ∀ v, (2 : ℝ)^localPrice * (B v * B v ^ t) ≤ (2 : ℝ) ^ charge v)
    (hq : ∀ v, charge v + q ≤ 30 * P)
    (ht : 0 < t) (cost : ℝ) (hp' : 0 < P) (hr : 2 ≤ radius)
    (hsmall : radius ^ (-C) * (finrank ℚ L : ℝ) < 2) (hprice : cost ≤ P * radius ^ (β - 1))
    (fw : Q484.Local.complexBallApproximation F)
    {k e : ℕ} {bound : ℝ} (hm : 0 < m) (hL : bound ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ bound * ((m ^ k : ℕ) : ℝ) ^ e)
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥),
    let A := stationTensor t endpoint
    let W := fun (v : Ideal (𝓞 F)) (i : V → Fin (t*d+1)) => (term v).map (eval (fun a => ((i a).val : F)))
    let T := fun v i => stationTensor t (W v i)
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

theorem FixedRawSite.raw {Base : Type} [Field Base] [NumberField Base]
    {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len : ℕ} {t m q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {places : Finset (Ideal (𝓞 F))} {P radius β C D ε : ℝ}
    {endpoint : SliceArray H rows N len F}
    {term : Ideal (𝓞 F) → SliceArray H rows N len (MvPolynomial V F)}
    {d : ℕ} {ii : L} {σ₀ : F →ₐ[ℚ] ℂ} {receiving : Prop}
    (h : FixedRawSite prime place t m q places P radius β C D ε endpoint term d ii σ₀ receiving) :
    RawSite t m q places P radius β C D ε endpoint term d ii σ₀ receiving := by
  intro target build
  apply h
  intro _ same
  exact build prime place same
#print axioms FixedRawSite.raw
end Q484.SingleCrystal
