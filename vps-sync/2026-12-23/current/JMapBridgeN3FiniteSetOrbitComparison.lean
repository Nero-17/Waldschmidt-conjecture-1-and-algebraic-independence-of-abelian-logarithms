import N3GridVariableCompletion
import Q484Recovery123
import Q484.CompareFull.Galois
import Q484.MovingCompare.Spaces
import Q484.Scales.ULimit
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

private theorem n3MarkedIm {F : Type} [Field F] [NumberField F]
    (w : F) (hw : w^2 = -1) (σ : F →ₐ[ℚ] ℂ) : (σ w).im ≠ 0 := by
  intro hi
  have hs : σ w ^ 2 = -1 := by rw [← map_pow,hw,map_neg,map_one]
  have hr := congrArg Complex.re hs
  simp [pow_two,Complex.mul_re,hi] at hr
  nlinarith [sq_nonneg (σ w).re]

/-- N3 merge, lines 755–836. Instantiate the shared layer seq,D,k,a,e and
the marked K₀ → F, root, samples,G,H,σ₀ and relative approximation from
the original trace construction. Supply ext,priced,flat from the flux
and extension inputs and fw at this field. Replace the moving predicate
parameters S,action,direction,η and the conjugate dimensions, slack,
fraction,gain,Y,err,model by N3Moving/N5 on the same orbits. For N3Grid
and N3Sample supply the actual finite places and strict weight, Gnodes,
d₁,poly,degree,den,den_clear,arch and the local register models with
core,volume₀,ρ,budget. Substitute x,bound,err,entry,localFit,cost from
that same local approximation. Recheck both calls after restoration. -/
theorem n3FiniteSetOrbitComparison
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
      let reps := bad.image (orbitEmbedding σ₀)
      ∀ (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ σ, represented reps σ →
      core (conjEmbedding σ) = core σ ∧ rep (conjEmbedding σ) = rep σ ∧
      copies (conjEmbedding σ) = copies σ ∧ rank (conjEmbedding σ) = rank σ)
    (shape : ∀ σ,
      let A := copies σ
      let I := rep σ
      let H := core σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack i ∧
      gain i ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 stage ∧
      (rank σ:ℝ) / ((A:ℝ)*I*H) ≤ fraction i)
    (Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (err : ∀ σ ∈ reps, ‖samples.map σ - Y σ‖ ≤ (2 : ℝ)^(-scale))
    (model : ∀ σ ∈ reps, RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ
      (copies σ) (rank σ) ((2:ℝ)^(seq i ^ power)) 0 (Y σ)),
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
  obtain ⟨C,δ,hδ,grid⟩ := n3OriginalFiniteSetGridCompletion paper hk ha power e 1 E hE
    prime E₀ V cGrid hcGrid
  have orbit := recovery123 paper hk ha ha1 e E₀ ext priced flat power slack fraction gain hsl hfr hgain
  refine ⟨C,δ,hδ,?_⟩
  filter_upwards [grid,orbit,((Q484.Scales.U_top hk).comp paper.m_top).eventually
    (eventually_ge_atTop 40),paper.D_top.eventually (eventually_gt_atTop 0)]
    with i gridAt orbitAt hstage hD
  intro stage t digits B u scale radius K₀ F fK nfK fF nf alg tower ft root hroot m n N ℓ
    hfield hdim0 width fw samples G hG clear H height σ₀ approx hOrig original
  let imag := algebraMap K₀ F root
  have himag : imag^2 = -1 := by
    unfold imag
    rw [← map_pow,hroot,map_neg,map_one]
  have imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ :=
    Q484.Criterion.conjEmbedding_ne imag himag
  constructor
  · intro d S action direction η bad reps core rep copies rank hdims shape Y err model
    have h1 : (1 : F ≃ₐ[K₀] F) ∉ bad := fun h => ((Finset.mem_filter.mp h).2.1) rfl
    obtain ⟨card,sep,away,_⟩ := Q484.CompareFull.galoisReps σ₀ root (n3MarkedIm imag himag σ₀) bad h1
    have other (σ) (hσ : σ ∈ reps) : σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
      constructor
      · intro eq
        rw [eq] at hσ
        exact away (Or.inl hσ)
      · intro eq
        rw [eq] at hσ
        exact away (Or.inr hσ)
    by_contra hn
    have large := le_of_not_gt hn
    have hpos : 0 < (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have weight : (D i : ℝ)^(-a) ≤ ∑ _σ ∈ reps, (2 : ℝ) / (Module.finrank ℚ F : ℝ) := by
      change reps.card = bad.card at card
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,card]
      apply (le_div_iff₀ hpos).mpr
      exact large.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    unfold n4ComplexAt at orbitAt
    try dsimp only at orbitAt
    exact orbitAt F m n N ℓ hfield hdim0 width fw samples G hG clear H height σ₀ imaginary
      approx reps sep other weight hOrig core rep copies rank hdims shape Y err model
  · intro core volume₀ ρ hs hcore hwidth hn hN hgrid budget hC hcap places hover height' hh
      hplaces Gnodes large d₁ hd₁ poly degree sample den den_ne den_clear arch model nonzero
      weight primePlace mem K embed x bound err hb hd hle cost entry localFit
    have hu : 40 ≤ (stage : ℝ) := by exact_mod_cast (show 40 ≤ stage from hstage)
    have posD : 0 < (D i : ℝ) := by exact_mod_cast (show 0 < D i from hD)
    have active : places.Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty] at weight
      exact (Real.rpow_pos_of_pos posD (-a)).not_ge weight.le
    obtain ⟨v₀,hv₀⟩ := active
    letI : Nonempty (↥places × (F →ₐ[ℚ] ℂ)) := ⟨⟨⟨v₀,hv₀⟩,σ₀⟩⟩
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp hdim0
    let w : sliceWords m ℓ := fun _ => false
    have nonneg (z : ℂ) : 0 ≤ Real.logb 2 (max 1 ‖z‖) :=
      Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
    have hH : normalizedLogNorm G / Real.log 2 ≤ H :=
      (le_add_of_nonneg_right (nonneg (σ₀ (samples (w,(d,w)) (d,w))))).trans
        (height σ₀ (w,(d,w)) (d,w))
    have den_bound (v) (hv : v ∈ places) (j : V → ℤ) (hj : ∀ z, j z ∈ Gnodes v z) :
        normalizedLogNorm (den v j) / Real.log 2 ≤ height' :=
      (le_add_of_nonneg_right (nonneg (σ₀ (sample v j (w,(d,w)) (d,w))))).trans
        (arch v hv j hj σ₀ (w,(d,w)) (d,w))
    have hclear (r : Row m ℓ) (c : Col n m N ℓ) : IdealClears G (original r c) := by
      let z := sliceCoords n m N ℓ (r,c)
      exact clear (z.1,z.2.1) z.2.2
    have harch (σ : F →ₐ[ℚ] ℂ) (r : Row m ℓ) (c : Col n m N ℓ) :
        normalizedLogNorm G / Real.log 2 + Real.logb 2 (max 1 ‖σ (original r c)‖) ≤ H := by
      let z := sliceCoords n m N ℓ (r,c)
      exact height σ (z.1,z.2.1) z.2.2
    let X := fun σ : F →ₐ[ℚ] ℂ =>
      (WithLp.toLp 2 (fun z => σ (readMatrix samples z)) : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) := WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
    have hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ 1*(seq i:ℝ)^e := by
      simpa only [one_mul] using hfield
    exact gridAt (F := F) core volume₀ ρ m n N ℓ hs hu ext priced flat hcore hwidth hn hN hgrid
      budget hC hcap places scale rfl hover hf height' hh radius rfl fw imag himag hplaces Gnodes
      large d₁ hd₁ poly degree den den_ne den_clear arch den_bound model hdim0 width nonzero
      weight original H G hG hclear harch hH hOrig σ₀ (imaginary σ₀) X (fun _ _ _ => rfl)
      Z (fun _ _ => rfl) approx x bound err hb hd hle cost entry localFit

#print axioms n3FiniteSetOrbitComparison
end Q484.Unnumbered20
