import JMapBridgeN3GridVariableCompletion
import Q484.OnePlaceFull.LetterBudget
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

/- N3Grid → N3Sample, at the all-node contradiction. Substitute the
   original finite sets G and their cardinality estimates, the degree of
   the replacement and its polynomial, and the original den, arch and
   local models at each integer tuple. Supply the original localFit and
   cost at the same place and the strict weight of the sampled places.
   The separate comparison in N3OriginalGridComparison remains upstream. -/
theorem n3OriginalFiniteSetGridCompletion
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (power e : ℕ)
    (fieldBound E : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime] (E₀ : ℝ)
    (V : Type) [Fintype V] [DecidableEq V] (cGrid : ℝ) (hcGrid : E+1 ≤ cGrid) :
    ∃ C : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F : Type} [Field F] [NumberField F] (core volume₀ ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (hcore : 0 < core)
    (hwidth : ρ ≤ ⌊(volume₀:ℝ)*core*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (scaleEq : scale = precision a (seq i) (D i))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (G : Ideal (𝓞 F) → V → Finset ℤ)
    (large : ∀ v ∈ places, ∀ z, scale * radius ^ cGrid < ((G v z).card : ℝ))
    (d₁ : ℕ) (hd₁ : (d₁ : ℝ) ≤ scale * radius ^ E)
    (poly : Ideal (𝓞 F) → SliceArray n m N ℓ (MvPolynomial V F))
    (degree : ∀ v ∈ places, ∀ r c, (readMatrix (poly v) (r,c)).totalDegree ≤ (m*ℓ+2)*d₁),
    let sample := fun (v : Ideal (𝓞 F)) (j : V → ℤ) =>
      (poly v).map (MvPolynomial.eval (fun a => (j a : F)))
    ∀ (den : Ideal (𝓞 F) → (V → ℤ) → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ G v z) → den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ G v z) → ∀ a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ G v z) → ∀ (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i : V → ℤ, (∀ z, i z ∈ G v z) → normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (model : ∀ v ∈ places, ∀ j : V → ℤ, (∀ z, j z ∈ G v z) → ∀ (σ : F →ₐ[ℚ] ℂ), ∃ a b : ℕ,
      0 < a ∧ 0 < b ∧ volume₀ ≤ a*b ∧
      logb 2 ((a:ℝ)*b*core) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) +
        1/(stage:ℝ)^205 ∧
      1000*logb 2 stage ≤ ((m*ℓ:ℕ):ℝ)-logb 2 a-2*logb 2 core ∧ stage^1000 ≤ b ∧
      RegisterModel (Fin core) (Fin b) n m N ℓ a digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ δ))) ((sample v j).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) < ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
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
    ∀ (x : ∀ v, V → K v) (bound err : ↥places → ℝ)
    (hb : ∀ v, 1 ≤ bound v) (hd : ∀ v, 0 ≤ err v) (hle : ∀ v, err v ≤ bound v)
    (cost : ∀ v, err v * (bound v)^t ≤ (2 : ℝ)^(-scale))
    (entry : ∀ v r c, ‖embed v (original r c)‖ ≤ bound v)
    (localFit : ∀ v r c, ‖embed v (original r c) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v)
        (readMatrix (poly v.val) (r,c)))‖ ≤ err v), False := by
  obtain ⟨C,δ,hδ,run⟩ :=
    n3GridVariableCompletion paper hk ha power e fieldBound E 1 hE prime E₀
  refine ⟨C,δ,hδ,?_⟩
  have topD : Tendsto (fun i => (D i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp paper.D_top
  -- Only the count clause uses the shifted exponent. The degree uses E itself.
  filter_upwards [run, Q484.CompareFull.gridAbsorb paper.m_top topD paper.log_R
    paper.log_D hk ha E cGrid hcGrid (Fintype.card V),
    Q484.OnePlaceFull.letterBudget paper.m_top topD paper.log_R paper.log_D hk ha
      (E-1) cGrid (by linarith) (Fintype.card V) 1] with i source absorb letters
  intro stage t digits B u F fF nf core volume₀ ρ m n N ℓ hs hu ext priced flat
    hcore hwidth hn hN hgrid budget hC hcap places ne scale scaleEq hover hf height hh radius heqr
    fw imag himag hplaces G large d₁ hd₁ poly degree sample den den_ne den_clear
    arch den_bound model hdim hdims nonzero weight original H₀ origDen hneDen clear origHeight hH
    hOrig σ₀ hne X hX Z hZ approx primePlace mem K embed x bound err hb hd hle cost entry localFit
  let size := ⌊scale * radius ^ cGrid⌋₊ + 1
  let L := V → Fin size
  have hml : m*ℓ ≤ stage := by
    have hnlog := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (show (1:ℝ) ≤ Fintype.card (sliceData n m N ℓ) by exact_mod_cast (Nat.succ_le_of_lt hdim))
    have hreal : ((m*ℓ:ℕ):ℝ) ≤ (stage:ℝ) := by linarith only [hdims,hnlog,hu]
    exact_mod_cast hreal
  have hsz : t * ((m*ℓ+2)*d₁) < size := by
    apply absorb.1 m ℓ d₁ size hml
    · rw [scaleEq,heqr] at hd₁
      exact hd₁
    · have h : scale * radius ^ cGrid ≤ (size:ℝ) := by
        simpa only [size,Nat.cast_add,Nat.cast_one] using
          (Nat.lt_floor_add_one (scale * radius ^ cGrid)).le
      exact (show precision a (seq i) (D i) * smoothR (seq i) ^ cGrid ≤ (size:ℝ) by
        rw [← scaleEq, ← heqr]; exact h)
  have hl : (Fintype.card L : ℝ) ≤ (2:ℝ)^(1*u) := by
    unfold L size
    rw [scaleEq,heqr]
    exact letters.2.2.2 V rfl
  have hcard (v) (hv : v ∈ places) (z : V) : size ≤ (G v z).card := by
    have h0 : 0 ≤ scale * radius ^ cGrid := by
      rw [scaleEq,heqr]
      exact mul_nonneg letters.2.1 (Real.rpow_nonneg (smoothR_pos _).le _)
    exact Nat.succ_le_of_lt ((Nat.floor_lt h0).mpr (large v hv z))
  let grid := fun (v : Ideal (𝓞 F)) (z : V) (j : Fin size) =>
    if hv : v ∈ places then (G v z).orderEmbOfFin rfl (Fin.castLE (hcard v hv z) j)
    else (0 : ℤ)
  have inj : ∀ v ∈ places, ∀ z, Function.Injective (grid v z) := by
    intro v hv z j j' eq
    simp only [grid,dif_pos hv] at eq
    have hcast := ((G v z).orderEmbOfFin rfl).injective eq
    have hval := congrArg (fun a : Fin (G v z).card => a.val) hcast
    exact Fin.ext hval
  let node := fun v (j : L) (z : V) => grid v z (j z)
  have member (v) (hv : v ∈ places) (j : L) (z : V) : node v j z ∈ G v z := by
    simp only [node,grid,dif_pos hv]
    exact Finset.orderEmbOfFin_mem _ _ _
  letI : Nonempty (↥places × L × (F →ₐ[ℚ] ℂ)) :=
    ⟨(Classical.choice ne).1,(fun _ => ⟨0,Nat.succ_pos _⟩),(Classical.choice ne).2⟩
  exact source (F := F) (L := L) core volume₀ ρ m n N ℓ hs hu ext priced flat
    hcore hwidth hn hN hgrid budget hC hcap places scale scaleEq hover hf hl height hh radius heqr
    fw imag himag hplaces V size ((m*ℓ+2)*d₁) (Equiv.refl L) hsz grid inj poly degree
    (fun v j => den v (node v j))
    (fun v hv j => den_ne v hv _ (member v hv j))
    (fun v hv j => den_clear v hv _ (member v hv j))
    (fun v hv j => arch v hv _ (member v hv j))
    (fun v hv j => den_bound v hv _ (member v hv j))
    (fun v hv j => model v hv _ (member v hv j))
    hdim hdims nonzero weight original H₀ origDen hneDen clear origHeight hH
    hOrig σ₀ hne X hX Z hZ approx x bound err hb hd hle cost entry localFit

#print axioms n3OriginalFiniteSetGridCompletion
end Q484.Unnumbered20
