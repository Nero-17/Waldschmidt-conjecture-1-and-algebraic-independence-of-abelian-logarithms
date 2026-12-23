import Q484.OnePlaceFull.SingleWeightedGrid
import JMapBridgeN10WeightedSiteSelection
import N10ActualSampleHeight

-- N11Tests: at the chosen accuracy and large j supply finite places, global
-- bounds, shifts, grid, hsample, path costs and N5 SinglePresented on S.
namespace Q484.OnePlaceFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

def n11SelectedGridExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E A η exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    ∀ (F V : Type) [Field F] [NumberField F] [Fintype V] [DecidableEq V] (size d₁ : ℕ) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card (V → Fin size):ℝ) ≤ (2:ℝ)^(A*u))
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (K v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (X : Type) [Fintype X] [DecidableEq X]
    (ops : Fin (m*ℓ) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F),
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    ∀

    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (S : Ideal (𝓞 F) → (V → Fin size) → Finset (F →ₐ[ℚ] ℂ))
    (hfree : ∀ v ∈ places, ∀ i σ, σ ∈ S v i → conjEmbedding σ ≠ σ)
    (hmass : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      ((S v i ∪ (S v i).image conjEmbedding).card : ℝ))
    (shift : Ideal (𝓞 F) → Fin (m*ℓ) × Bool → Matrix X X (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hsize : t*((m*ℓ+2)*d₁) < size)
    (degree : ∀ v ∈ places, ∀ a i j, (shift v a i j).totalDegree ≤ d₁)
    (x : ∀ v, V → K v) (H B₁ δ : ↥places → ℝ)
    (hH₁ : ∀ v, 1 ≤ H v) (hB : ∀ v, 1 ≤ B₁ v) (hd : ∀ v, 0 ≤ δ v) (hd₁ : ∀ v, δ v ≤ 1)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H v) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H v)
    (hm : ∀ v a i j, ‖embed v (ops a i j)‖ ≤ B₁ v)
    (heval : ∀ v a i j, ‖embed v (ops a i j) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (shift v.val a i j))‖ ≤ δ v)
    (hbudget : ∀ v, H v * (δ v * B₁ v ^ (m*ℓ) * H v) *
      (H v * (B₁ v ^ (m*ℓ) * H v)) ^ t ≤ (2:ℝ)^(-scale)),
    let poly := fun v => sliceMatrix (shift v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let samples := fun v (i : V → Fin size) =>
      (poly v).map (MvPolynomial.eval (fun a => (grid v a (i a) : F)))
    ∀
    {ι β : Type} (baseDen : ι → Ideal (𝓞 F)) (s : Finset ι)
    (paths : ↥places → (V → Fin size) → ReadIndex n m N ℓ → Finset β) (pathLen : β → ℕ)
    (factors : ↥places → (V → Fin size) → ReadIndex n m N ℓ → (j : β) → Fin (pathLen j) → F)
    (depth : ℕ) (cost a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hcost : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ cost * Real.log 2)
    (hk : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, pathLen j ≤ depth)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, readMatrix (samples v.val i) (r,c) =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (hSample : (depth : ℝ) * s.card * cost + (a + (depth : ℝ) * h) ≤ scale * radius^E)
    (node : ∀ v ∈ places, ∀ i σ, σ ∈ S v i →
      SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j)
        (some exponent) power K₀ C₀ ((samples v i).map σ)), False

theorem n11SelectedGridReadExclusion {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (len power : ℕ) (η₀ E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∀ᶠ j in atTop,
    n11SelectedGridExcluded M D k (exponent d k) p e C E A η accuracy d len power η₀ E₀ z K₀ C₀ initial j := by
  obtain ⟨accuracy,hpos,run⟩ := singleWeightedGridComparison hm hd hr hl hk hdim p e C E A η
    hE hη targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit
  filter_upwards [run len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit]
    with j exclude
  unfold n11SelectedGridExcluded
  intro U u t scale radius F V _ _ _ _ size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ ops out input original origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
    Z₀ hz₀ approx S hfree hmass shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval
    hbudget poly samples ι β baseDen s paths pathLen factors depth cost a h ha hh hneD hcost
    hcount hlen hf hx hsample hSample node
  obtain ⟨reps,sub,sep,_,_,mass,_⟩ :=
    n10WeightedSiteSelection places radius η S hfree hmass
  have hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i := by
    intro v hv i σ hσ hc
    exact Finset.disjoint_left.mp (sep v hv i) hc (Finset.mem_image.mpr ⟨σ,hσ,rfl⟩)
  have facts := n10ActualSampleHeight places samples baseDen s paths pathLen factors
    depth cost a h ha hh hneD hcost hcount hlen hf hx hsample
  let den := fun (v : ↥places) (i : V → Fin size) =>
    Q484.Local.maximalDen (readMatrix (samples v.val i))
  refine exclude F V size d₁ m n N ℓ hfield hL fw places hnePlaces hs K embed hdense
    prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀ X ops out input
    origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
    reps hsep mass shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval
    hbudget ((depth : ℝ) * s.card * cost + (a + (depth : ℝ) * h)) den
    (fun v i => (facts v.val v.property i).1)
    (fun v i r c => (facts v.val v.property i).2.1 (r,c))
    (fun v i σ r c => ((facts v.val v.property i).2.2.2 σ).1 (r,c))
    ?_ hSample (fun v hv i σ hσ => node v hv i σ (sub v hv i hσ))
  intro v i
  exact (facts v.val v.property i).2.2.1.trans
    (le_add_of_nonneg_right (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hh)))

#print axioms n11SelectedGridReadExclusion
end Q484.OnePlaceFull
