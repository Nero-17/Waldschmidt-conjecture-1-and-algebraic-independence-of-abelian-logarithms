import Q484Recovery123
import N4VariableSampleCompletion

open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Perimeter Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open Q484.Unnumbered Asymptotics
open scoped NumberField Classical Matrix.Norms.Frobenius
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open IsDedekindDomain
set_option maxHeartbeats 14000000

/- Conditional interface for N4, at the arithmetic contradiction before
N3Moving / N3Sample. Replace ext, priced, flat and fw by the corresponding
extension, boundary, flat witness and ball approximation results. The caller
must build the field and original sample estimates, the scale bounds and the
disjunction from the actual place selection. In the complex case supply the
orbit data, widths and RawModel. In the finite case specialize the fixed
sample family at δ and supply its denominators, completion fit and register
models. Eliminate these inputs at the N4 call site and recheck downstream. -/
theorem n4OriginalBranchElim {seq D : ℕ → ℕ} (paper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (power e : ℕ) (E₀ E countBound : ℝ) (hE : 0 ≤ E) (prime : ℕ) [Fact prime.Prime]
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (slack fraction gain : ℕ → ℝ)
    (hs : slack =o[atTop] (fun i => 1 / (auxU k (seq i):ℝ)^201))
    (hf : fraction =o[atTop] (fun i => ((auxU k (seq i):ℝ)^500)⁻¹))
    (hg : Tendsto gain atTop atTop) :
    ∃ C : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage:ℝ)
    let scale := precision a (seq i) (D i)
    let radius := smoothR (seq i)
    let cap := (2:ℝ)^(seq i ^ power)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (samples i j)) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (samples i j)‖) ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (hOrig : H ≤ (seq i:ℝ) * radius^E₀),
    let original : Matrix (Row m ℓ) (Col n m N ℓ) F :=
      Matrix.of fun r d => readMatrix samples (r,d)
    let X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
      fun σ => WithLp.toLp 2 (fun z => σ (original z.1 z.2))
    let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
      WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
    ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖ →
    ((∃ (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (other : ∀ σ ∈ reps, σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀)
    (weight : (D i : ℝ)^(-a) ≤ ∑ _σ ∈ reps, (2 : ℝ) / (Module.finrank ℚ F : ℝ))
    (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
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
    , ∀ σ ∈ reps, RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ
      (copies σ) (rank σ) cap 0 (Y σ))
    ∨ (∃ (L : Type) (fL : Fintype L), letI := fL;
       ∃ (core volume₀ ρ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (hcore : 0 < core)
    (hwidth : ρ ≤ ⌊(volume₀:ℝ)*core*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (places : Finset (Ideal (𝓞 F))) (ne : Nonempty (↥places × L × (F →ₐ[ℚ] ℂ)))
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → L → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height)
    (model : ∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ), ∃ a b : ℕ,
      0 < a ∧ 0 < b ∧ volume₀ ≤ a*b ∧
      logb 2 ((a:ℝ)*b*core) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) +
        1/(stage:ℝ)^205 ∧
      1000*logb 2 stage ≤ ((m*ℓ:ℕ):ℝ)-logb 2 a-2*logb 2 core ∧ stage^1000 ≤ b ∧
      RegisterModel (Fin core) (Fin b) n m N ℓ a digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ δ))) ((sample v j).map σ))
    (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (weight : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(prime : ℤ)}).ramificationIdx' v *
      (Ideal.span {(prime : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (primePlace : ↥places → HeightOneSpectrum (𝓞 F))
    (placeEq : ∀ v, (primePlace v).asIdeal = v.val)
    (mem : ∀ v, (prime : 𝓞 F) ∈ (primePlace v).asIdeal)
    (coeff : ∀ v, L → ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)))
    , ∀ v, let ev := algebraMap F (ValuedCompletion (pNorm prime (primePlace v) Fact.out (mem v)));
      ‖(fun j : (Fin t → Row m ℓ) × (Fin t → Col n m N ℓ) =>
        (∏ k, ev (original (j.1 k) (j.2 k))) -
        ∑ l, coeff v l * ∏ k, ev (readMatrix (sample v.val l) (j.1 k,j.2 k)))‖ ≤
          (2 : ℝ) ^ (-scale))) → False := by
  obtain ⟨C,δ,hδ,hfin⟩ :=
    n4VariableSampleCompletion paper hk ha power e 1 E countBound hE prime E₀
  refine ⟨C,δ,hδ,?_⟩
  filter_upwards [hfin, recovery123 paper hk ha ha1 e E₀ ext priced flat power
    slack fraction gain hs hf hg] with i finiteRun complexRun
  intro stage t digits B u scale radius cap F instF nf m n N ℓ hfield hdim0 hwidth
    fw samples G hG clear H height σ₀ imaginary hOrig original X Z approx branch
  rcases branch with complexCase | finiteCase
  · obtain ⟨reps,sep,other,weight,core,rep,copies,rank,hdims,shape,Y,err,model⟩ := complexCase
    exact complexRun F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height
      σ₀ imaginary approx reps sep other weight hOrig core rep copies rank hdims shape Y err model
  obtain ⟨L,fL,rest⟩ := finiteCase
  letI : Fintype L := fL
  obtain ⟨core,volume₀,ρ,hm,hu,hcore,hw,hn,hN,hgrid,budget,hC,hcap,places,ne,
    hover,hl,ht,hh,imag,himag,hplaces,sample,den,den_ne,den_clear,arch,den_bound,
    model,nonzero,weight,primePlace,placeEq,mem,coeff,fit⟩ := rest
  letI : Nonempty (↥places × L × (F →ₐ[ℚ] ℂ)) := ne
  have clean (r : Row m ℓ) (d : Col n m N ℓ) : IdealClears G (original r d) := by
    let z := sliceCoords n m N ℓ (r,d)
    exact clear (z.1,z.2.1) z.2.2
  have price (σ : F →ₐ[ℚ] ℂ) (r : Row m ℓ) (d : Col n m N ℓ) :
      normalizedLogNorm G / Real.log 2 + Real.logb 2 (max 1 ‖σ (original r d)‖) ≤ H := by
    let z := sliceCoords n m N ℓ (r,d)
    exact height σ (z.1,z.2.1) z.2.2
  have cost : normalizedLogNorm G / Real.log 2 ≤ H := by
    let r : Row m ℓ := fun _ _ => 0
    let d : Col n m N ℓ := fun _ => ⟨0,hdim0⟩
    apply le_trans _ (price σ₀ r d)
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (le_max_left _ _))
      (Real.log_nonneg (by norm_num)))
  have fieldCost : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ 1*(seq i:ℝ)^e :=
    by rw [one_mul]; exact hfield
  exact finiteRun (F := F) (L := L) core volume₀ ρ m n N ℓ hm hu ext priced flat hcore hw
    hn hN hgrid budget hC hcap places scale rfl hover fieldCost hl ht hh radius rfl
    fw imag himag hplaces sample den den_ne den_clear arch den_bound model hdim0 hwidth
    nonzero weight original H G hG clean price cost hOrig σ₀ (imaginary σ₀)
    X (fun _ _ _ => rfl) Z (fun _ _ => rfl) approx primePlace placeEq mem coeff fit

#print axioms n4OriginalBranchElim
end Q484.Unnumbered20
