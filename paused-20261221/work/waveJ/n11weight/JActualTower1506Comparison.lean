import JActualTowerNextNodes
import JActualTower1431Representatives
import N11Test
import Q484.OnePlaceFull.WeightedOperator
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
theorem tower1506Comparison {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*exponent d k)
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
    (w : ℝ) (hw₀ : (D j:ℝ)^(-exponent d k) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (X : Type) [Fintype X] [DecidableEq X]
    (ops : Fin (m*ℓ) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F),
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    ∀

    (originalJoint : JointOperators ops out input ((M j:ℝ) * radius^C))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (B : Type) [Field B] [NumberField B] [Algebra B F] [FiniteDimensional B F] [Algebra B ℂ]
    (b : B) (hb : b ^ 2 = -1)
    (hbase : radius ^ (-η) * (Module.finrank ℚ B : ℝ) ≤ 2)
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
    (common : ℕ) (hcommon : common ≠ 0)
    (bounds : ∀ v ∈ places, ∀ i : V → Fin size,
      ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 0 ≤ W ∧
      (∀ y : F, ((∃ t a b, y = MvPolynomial.eval (fun z => (grid v z (i z) : F))
          (shift v t a b)) ∨ (∃ a b, y = out a b) ∨ (∃ a b, y = input a b)) →
        y = 0 ∨ ∃ (d : ℕ) (s : Finset ℕ) (a : ℕ → F) (m : ℕ → ℤ) (A R : ℝ),
          d ≠ 0 ∧ d ∣ common ∧ y = (∑ j ∈ s, a j * (m j : F)) / (d : F) ∧ 0 ≤ A ∧
          (∀ j ∈ s, IdealClears G (a j)) ∧
          (∀ (σ : F →ₐ[ℚ] ℂ) j, j ∈ s → ‖σ (a j)‖ ≤ A) ∧
          (∀ j ∈ s, ‖(m j : ℂ)‖ ≤ R) ∧ (s.card : ℝ) * (A * R) ≤ W) ∧
      normalizedLogNorm ((G * Ideal.span ({(common : 𝓞 F)} : Set (𝓞 F)))^(m*ℓ+2)) / Real.log 2 +
        Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(m*ℓ+1) * W^2 * W^(m*ℓ))) ≤ scale * radius^E)
    (node : ∀ v : ↥places, ∀ i (φ : F →ₐ[B] ℂ),
      SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j)
        (some accuracy) power K₀ C₀ ((samples v.val i).map (φ.restrictScalars ℚ))), False := by
  obtain ⟨accuracy,hpos,run⟩ := singleWeightedGridComparisonLocalTests hm hd hr hl hk hdim p e C E A η
    hE hη targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit
  filter_upwards [run len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit]
    with j exclude
  intro U u t scale radius F V _ _ _ _ size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ ops out input original originalJoint σ₀ hne X₀ hx₀
    Z₀ hz₀ approx B _ _ _ _ _ b hb hbase shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval
    hbudget poly samples common hcommon bounds node
  have sampleJoint := actualTowerNextNodes places shift grid out input common hcommon (scale * radius^E) bounds
  let P := fun (z₁ : ↥places × (V → Fin size)) (τ : F →ₐ[ℚ] ℂ) =>
    SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j)
      (some accuracy) power K₀ C₀ ((samples z₁.1.val z₁.2).map τ)
  obtain ⟨R, _, sep, _, weight, allNodes⟩ :=
    tower1431Representatives (F := F) (K := B) b hb P
      (fun z₁ _ φ _ => node z₁.1 z₁.2 φ)
  have hF : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  have hB' : (0 : ℝ) < (Module.finrank ℚ B : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ B)
  have mass : radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ 2 * (R.card : ℝ) := by
    apply (le_div_iff₀ hF).mp
    rw [weight]
    exact (le_div_iff₀ hB').mpr hbase
  obtain ⟨G,hG,hG₀,clear₀,height₀⟩ := originalJoint.height
  have data (v : ↥places) (i : V → Fin size) : SliceHeight (samples v.val i) (scale * radius^E) :=
    evalHeight (shift v.val) out input _ (sampleJoint v.val v.property i)
  unfold SliceHeight at data
  choose den hden hcost clear height using data
  exact exclude F V size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X ops out input G hG clear₀ _ height₀ hG₀ le_rfl σ₀ hne X₀ hx₀ Z₀ hz₀ approx (fun _ _ => R)
    (fun _ _ σ => sep σ.val σ.property) (fun _ _ _ => mass) 
    shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval hbudget
    (scale * radius^E) den hden clear height hcost le_rfl (fun v i σ => allNodes (v, i) σ.val σ.property)

#print axioms tower1506Comparison
end Q484.OnePlaceFull
