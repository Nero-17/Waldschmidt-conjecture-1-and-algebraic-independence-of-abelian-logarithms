import JMapBridgeN3FiniteSetOrbitComparison
import JMapBridgeN3MovingOrbitLocalModels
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
open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open Q484.Unnumbered Asymptotics
open scoped Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

private theorem n3CommonRootIm {F : Type} [Field F] [NumberField F]
    (w : F) (hw : w^2 = -1) (σ : F →ₐ[ℚ] ℂ) : (σ w).im ≠ 0 := by
  intro hi
  have hs : σ w ^ 2 = -1 := by rw [← map_pow,hw,map_neg,map_one]
  have hr := congrArg Complex.re hs
  simp [pow_two,Complex.mul_re,hi] at hr
  nlinarith [sq_nonneg (σ w).re]

/- N3, lines 755–833. At the common comparison call replace paper, hk, ha,
ha1, power, e, E, prime, E₀, V and cGrid by the original scales and grid.
Use the flux proof for ext, priced, flat and the spectral estimates for
slack, fraction, gain. Supply the original marked extension, root, field
and width bounds, fw, samples, G, clear, height, σ₀, approx and hOrig once.
N3Moving/N5 must give the actual S, action, direction, η and each bad γ's
exceptional space, shape, approximation and model. N3Grid/N3Sample must
give the places and strict weight, Gnodes, polynomial and degree, clearing
ideals, archimedean bounds, register models and local fits with their budgets.
Recheck both branches once those original inputs are restored. -/
theorem n3CommonLocalOrbitGrid
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (power e : ℕ)
    (E : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ)
    (V : Type) [Fintype V] [DecidableEq V] (cGrid : ℝ) (hcGrid : E+1 ≤ cGrid)
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (slack fraction gain : ℕ → ℝ)
    (hsl : slack =o[atTop] (fun i => 1 / (auxU k (seq i):ℝ)^201))
    (hfr : fraction =o[atTop] (fun i => ((auxU k (seq i):ℝ)^500)⁻¹))
    (hgain : Tendsto gain atTop atTop) :
    ∃ C : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    let scale := precision a (seq i) (D i)
    let radius := smoothR (seq i)
    ∀ {K₀ F : Type} [Field K₀] [NumberField K₀] [Field F] [NumberField F]
      [Algebra K₀ F] [IsScalarTower ℚ K₀ F] [Fintype (F ≃ₐ[K₀] F)]
      (root : K₀) (hroot : root^2 = -1) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (samples i j)) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (samples i j)‖) ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ)
    (approx : let X : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => σ₀ (readMatrix samples z))
      let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
      ‖X - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (hOrig : H ≤ (seq i:ℝ) * radius^E₀),
    let original : Matrix (Row m ℓ) (Col n m N ℓ) F :=
      Matrix.of (fun r c => readMatrix samples (r,c))
    (∀ (d : ℕ) (S : AddSubgroup ((Fin k → Fin d) → ZMod ((seq i)^k)))
      (action : (F ≃ₐ[K₀] F) → (Matrix (Fin d) (Fin d) (ZMod ((seq i)^k)))ˣ)
      (direction : Fin d → ℂ) (η : ℝ),
      let bad := Finset.univ.filter (fun γ : F ≃ₐ[K₀] F =>
        γ ≠ 1 ∧ moving (m := seq i) S action direction (D i : ℝ) η γ)
      ∀ (localModels : ∀ γ ∈ bad, ∃ (core rep copies rank : ℕ) (Y : SliceArray n m N ℓ ℂ),
      (0 < copies ∧ 0 < rep ∧ 0 < core ∧
        logb 2 ((copies:ℝ)*rep*core) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack i ∧
        gain i ≤ (((m*ℓ:ℕ):ℝ) - logb 2 copies - 2 * logb 2 core) / logb 2 stage ∧
        (rank:ℝ) / ((copies:ℝ)*rep*core) ≤ fraction i) ∧
      ‖samples.map (orbitEmbedding σ₀ γ) - Y‖ ≤ (2 : ℝ)^(-scale) ∧
      RawModel (Fin core) (Fin rep) n m N ℓ copies rank ((2:ℝ)^(seq i ^ power)) 0 Y),
      (bad.card : ℝ) < (D i : ℝ)^(-a) * (Module.finrank ℚ F : ℝ)) ∧
    (∀ (core volume₀ ρ : ℕ) (hs : 0 < m*ℓ)
    (hcore : 0 < core)
    (hwidth : ρ ≤ ⌊(volume₀:ℝ)*core*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F)))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (Gnodes : Ideal (𝓞 F) → V → Finset ℤ)
    (large : ∀ v ∈ places, ∀ z, scale * radius ^ cGrid < ((Gnodes v z).card : ℝ))
    (d₁ : ℕ) (hd₁ : (d₁ : ℝ) ≤ scale * radius ^ E)
    (poly : Ideal (𝓞 F) → SliceArray n m N ℓ (MvPolynomial V F))
    (degree : ∀ v ∈ places, ∀ r c, (readMatrix (poly v) (r,c)).totalDegree ≤ (m*ℓ+2)*d₁),
    let sample := fun (v : Ideal (𝓞 F)) (j : V → ℤ) =>
      (poly v).map (MvPolynomial.eval (fun a => (j a : F)))
    ∀ (den : Ideal (𝓞 F) → (V → ℤ) → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ Gnodes v z) → den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ Gnodes v z) → ∀ a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ Gnodes v z) → ∀ (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (model : ∀ v ∈ places, ∀ j : V → ℤ, (∀ z, j z ∈ Gnodes v z) → ∀ (σ : F →ₐ[ℚ] ℂ), ∃ a b : ℕ,
      0 < a ∧ 0 < b ∧ volume₀ ≤ a*b ∧
      logb 2 ((a:ℝ)*b*core) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) +
        1/(stage:ℝ)^205 ∧
      1000*logb 2 stage ≤ ((m*ℓ:ℕ):ℝ)-logb 2 a-2*logb 2 core ∧ stage^1000 ≤ b ∧
      RegisterModel (Fin core) (Fin b) n m N ℓ a digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ δ))) ((sample v j).map σ))
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) < ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ)),
    let primePlace : ↥places → HeightOneSpectrum (𝓞 F) := fun v =>
      ⟨v.val, (hplaces v.val v.property).isPrime, nonzero v.val v.property⟩
    let mem : ∀ v, (prime : 𝓞 F) ∈ (primePlace v).asIdeal :=
      fun v => @second_mem_prime F _ _ prime v.val (hover v.val v.property)
    let K := fun v => ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v))
    let embed := fun v => algebraMap F (K v)
    ∀ (x : ∀ v, V → K v) (bound err : ↥places → ℝ)
    (hb : ∀ v, 1 ≤ bound v) (hd : ∀ v, 0 ≤ err v) (hle : ∀ v, err v ≤ bound v)
    (cost : ∀ v, err v * (bound v)^t ≤ (2 : ℝ)^(-scale))
    (entry : ∀ v r c, ‖embed v (original r c)‖ ≤ bound v)
    (localFit : ∀ v r c, ‖embed v (original r c) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v)
        (readMatrix (poly v.val) (r,c)))‖ ≤ err v), False) := by
  obtain ⟨C,δ,hδ,grid⟩ := n3FiniteSetOrbitComparison paper hk ha ha1 power e E hE
    prime E₀ V cGrid hcGrid ext priced flat slack fraction gain hsl hfr hgain
  have orbit := n3MovingOrbitLocalModels paper hk ha ha1 e E₀ ext priced flat power
    slack fraction gain hsl hfr hgain
  refine ⟨C,δ,hδ,?_⟩
  filter_upwards [grid,orbit,paper.D_top.eventually (eventually_gt_atTop 0)]
    with i gridAt orbitAt hD
  intro stage t digits B u scale radius K₀ F fK nfK fF nf alg tower ft root hroot m n N ℓ
    hfield hdim0 width fw samples G hG clear H height σ₀ approx hOrig original
  let imag := algebraMap K₀ F root
  have himag : imag^2 = -1 := by
    unfold imag
    rw [← map_pow,hroot,map_neg,map_one]
  have imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ :=
    Q484.Criterion.conjEmbedding_ne imag himag
  constructor
  · intro d S action direction η bad localModels
    have h1 : 1 ∉ bad := fun h => ((Finset.mem_filter.mp h).2.1) rfl
    have posD : 0 < (D i : ℝ) := by exact_mod_cast (show 0 < D i from hD)
    exact orbitAt K₀ F m n N ℓ posD hfield hdim0 width fw samples G hG clear H height
      σ₀ imaginary approx hOrig root (n3CommonRootIm imag himag σ₀) bad h1 localModels
  · exact (gridAt (K₀ := K₀) (F := F) root hroot m n N ℓ hfield hdim0 width fw
      samples G hG clear H height σ₀ approx hOrig).2

#print axioms n3CommonLocalOrbitGrid
end Q484.Unnumbered20
