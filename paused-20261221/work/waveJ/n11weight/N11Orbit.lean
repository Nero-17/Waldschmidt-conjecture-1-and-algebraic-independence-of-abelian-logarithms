import Q484.OnePlaceFull.WeightedOperator
import Q484.OnePlaceFull.Weight

namespace Q484.OnePlaceFull
open Q484.Criterion Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem n11Orbit (S : Finset (K →ₐ[ℚ] ℂ))
    (hne : ∀ σ ∈ S, conjEmbedding σ ≠ σ) :
    ∃ R : Finset (K →ₐ[ℚ] ℂ), R ⊆ S ∧
      (∀ σ ∈ R, conjEmbedding σ ∉ R) ∧ S ⊆ paired R ∧
      ((∀ σ ∈ S, conjEmbedding σ ∈ S) → S.card = 2 * R.card) := by
  let index := Fintype.equivFin (K →ₐ[ℚ] ℂ)
  let R := S.filter (fun σ => conjEmbedding σ ∉ S ∨ index σ < index (conjEmbedding σ))
  have sub : R ⊆ S := Finset.filter_subset _ _
  have sep : ∀ σ ∈ R, conjEmbedding σ ∉ R := by
    intro σ hσ hτ
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hσ
    obtain ⟨ht, hgt⟩ := Finset.mem_filter.mp hτ
    rw [conjEmbedding_twice] at hgt
    exact (not_lt_of_ge (hlt.resolve_left (not_not.mpr ht)).le)
      (hgt.resolve_left (not_not.mpr hs))
  have cover : S ⊆ paired R := by
    intro σ hσ
    rw [mem_paired]
    by_cases ht : conjEmbedding σ ∈ S
    · rcases lt_or_gt_of_ne (index.injective.ne (hne σ hσ)) with h | h
      · right
        apply Finset.mem_filter.mpr
        exact ⟨ht, Or.inr (by rw [conjEmbedding_twice]; exact h)⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hσ, Or.inr h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hσ, Or.inl ht⟩)
  refine ⟨R, sub, sep, cover, ?_⟩
  intro closed
  have eq : S = paired R := by
    apply Finset.ext
    intro σ
    refine ⟨fun h => cover h, ?_⟩
    intro hσ
    rcases (mem_paired R σ).mp hσ with h | h
    · exact sub h
    · simpa only [conjEmbedding_twice] using closed _ (sub h)
  exact (congrArg Finset.card eq).trans (paired_card R sep)

theorem n11FixedOrbitWeight (B : Type) [Field B] [NumberField B] [Algebra B K]
    [FiniteDimensional B K] [Algebra B ℂ]
    (hne : ∀ σ ∈ fixedSet B K, conjEmbedding σ ≠ σ)
    {threshold : ℝ} (h : threshold * (finrank ℚ B : ℝ) ≤ 1) :
    ∃ R : Finset (K →ₐ[ℚ] ℂ), R ⊆ fixedSet B K ∧
      (∀ σ ∈ R, conjEmbedding σ ∉ R) ∧
      threshold * (finrank ℚ K : ℝ) ≤ 2 * (R.card : ℝ) := by
  obtain ⟨R, sub, sep, cover, _⟩ := n11Orbit (fixedSet B K) hne
  refine ⟨R, sub, sep, ?_⟩
  have hc := Finset.card_le_card cover
  rw [paired_card R sep] at hc
  have hinj : Function.Injective (fun φ : K →ₐ[B] ℂ => φ.restrictScalars ℚ) := by
    intro φ ψ e
    exact AlgHom.ext fun y => DFunLike.congr_fun e y
  unfold fixedSet at hc
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card] at hc
  rw [← finrank_mul_finrank ℚ B K, Nat.cast_mul, ← mul_assoc]
  have ht := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (finrank B K) : (0 : ℝ) ≤ _)
  rw [one_mul] at ht
  exact ht.trans (by exact_mod_cast hc)

end Q484.OnePlaceFull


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

private theorem N11OrbitNode {B F : Type} [Field B] [NumberField B] [Field F] [NumberField F]
    [Algebra B F] [FiniteDimensional B F] [Algebra B ℂ]
    (P : (F →ₐ[ℚ] ℂ) → Prop) (h : ∀ φ : F →ₐ[B] ℂ, P (φ.restrictScalars ℚ))
    (σ : F →ₐ[ℚ] ℂ) (hs : σ ∈ fixedSet B F) : P σ := by
  unfold fixedSet at hs
  obtain ⟨φ, _, e⟩ := Finset.mem_image.mp hs
  exact e ▸ h φ
private noncomputable def N11OrbitEmbedding (F B : Type) [Field F] [NumberField F]
    [Field B] [NumberField B] [Algebra B F] [Algebra B ℂ] (φ : F →ₐ[B] ℂ) : F →ₐ[ℚ] ℂ :=
  φ.restrictScalars ℚ

def frozenN11OperatorOrbitExtensions (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E A η exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (j : ℕ)
    (F B : Type) [Field F] [NumberField F] [Field B] [NumberField B]
    [Algebra B F] [FiniteDimensional B F] [Algebra B ℂ] : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    ∀ (V : Type) [Fintype V] [DecidableEq V] (size d₁ : ℕ) (m n N ℓ : ℕ)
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

    (originalJoint : JointOperators ops out input ((M j:ℝ) * radius^C))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (hall : ∀ σ ∈ fixedSet B F, conjEmbedding σ ≠ σ)
    (hweight : radius ^ (-η) * (Module.finrank ℚ B : ℝ) ≤ 1)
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
    (sampleJoint : ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun a => (shift v a).map
        (MvPolynomial.eval (fun b => (grid v b (i b) : F)))) out input (scale * radius^E))
    (node : ∀ v ∈ places, ∀ i (φ : F →ₐ[B] ℂ),
      SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j)
        (some exponent) power K₀ C₀ ((samples v i).map (N11OrbitEmbedding F B φ))), False

theorem n11OperatorOrbitExtensions (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E A η exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (j : ℕ)
    (exclude : weightedOperatorExcluded M D k α p e C E A η exponent d len power η₀ E₀ z K₀ C₀ initial j)
    (F B : Type) [Field F] [NumberField F] [Field B] [NumberField B]
    [Algebra B F] [FiniteDimensional B F] [Algebra B ℂ] :
    frozenN11OperatorOrbitExtensions M D k α p e C E A η exponent d len power η₀ E₀ z K₀ C₀ initial j F B := by
  unfold frozenN11OperatorOrbitExtensions
  unfold weightedOperatorExcluded at exclude
  intro U u t scale radius V _ _ size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ ops out input original originalJoint σ₀ hne X₀ hx₀
    Z₀ hz₀ approx hall hweight shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval
    hbudget poly samples sampleJoint node
  refine Exists.elim (n11FixedOrbitWeight (K := F) B hall hweight) ?_
  intro R facts
  have sub := facts.1
  have hsep := facts.2.1
  have hw := facts.2.2
  exact exclude F V size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X ops out input originalJoint σ₀ hne X₀ hx₀ Z₀ hz₀ approx (fun (_ : Ideal (𝓞 F)) (_ : V → Fin size) => R)
    (fun _ _ _ => hsep) (fun _ _ _ => hw)
    shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval hbudget sampleJoint
    (fun v hv i σ hσ => N11OrbitNode (B := B) (F := F)
      (fun τ => SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j)
        (some exponent) power K₀ C₀ ((samples v i).map τ)) (node v hv i) σ (sub hσ))
#print axioms n11OperatorOrbitExtensions
end Q484.OnePlaceFull
