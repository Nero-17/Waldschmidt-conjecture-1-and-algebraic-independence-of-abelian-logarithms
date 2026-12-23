import Q484Recovery123
import Q484.CompareFull.Galois

open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Perimeter Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open Q484.Unnumbered Asymptotics
open scoped NumberField Classical Matrix.Norms.Frobenius
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/- N3Moving, moving branch of the strict count. At the recovery123 call
   specialize paper,hk,ha,ha1,e,C,power and hs,hf,hg to the original
   scales and costs, and discharge ext,priced,flat by the price data.
   Use the actual B,F,imag,hi,σ₀,imaginary and the nonidentity moving
   set bad. Supply hD,hfield,hdim0,hwidth,fw from the chosen level.
   Keep the original samples,G,hG,clear,H,height,hOrig and approx.
   Discharge localModels separately for each γ with its own exceptional
   space W and the corresponding shape, absolute error and RawModel.
   No common W or externally synchronized dimensions are required. -/
theorem n3MovingOrbitLocalModels {M D : ℕ → ℕ} (paper : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (e : ℕ) (C : ℝ)
    (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (power : ℕ) (slack fraction gain : ℕ → ℝ)
    (hs : slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201))
    (hf : fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹))
    (hg : Tendsto gain atTop atTop) :
    ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := precision α (M j) (D j)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    ∀ (B F : Type) [Field B] [NumberField B] [Field F] [NumberField F]
      [Algebra B F] [IsScalarTower ℚ B F] (m n N ℓ : ℕ)
      (hD : 0 < (D j : ℝ))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (samples i j)) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (samples i j)‖) ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (approx : let X : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => σ₀ (readMatrix samples z))
      let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
      ‖X - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (hOrig : H ≤ (M j:ℝ) * radius^C)
    (imag : B) (hi : (σ₀ (algebraMap B F imag)).im ≠ 0)
    (bad : Finset (F ≃ₐ[B] F)) (h1 : 1 ∉ bad)
    (localModels : ∀ γ ∈ bad, ∃ (core rep copies rank : ℕ) (Y : SliceArray n m N ℓ ℂ),
      (0 < copies ∧ 0 < rep ∧ 0 < core ∧
        logb 2 ((copies:ℝ)*rep*core) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
        gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 copies - 2 * logb 2 core) / logb 2 U ∧
        (rank:ℝ) / ((copies:ℝ)*rep*core) ≤ fraction j) ∧
      ‖samples.map (orbitEmbedding σ₀ γ) - Y‖ ≤ (2 : ℝ)^(-scale) ∧
      RawModel (Fin core) (Fin rep) n m N ℓ copies rank cap 0 Y),
    (bad.card : ℝ) < (D j : ℝ)^(-α) * (Module.finrank ℚ F : ℝ) := by
  filter_upwards [recovery123 paper hk ha ha1 e C ext priced flat power slack fraction gain hs hf hg]
    with j exclude
  intro U u scale radius cap B F _ _ _ _ _ _ m n N ℓ hD hfield hdim0 hwidth fw
    samples G hG clear H height σ₀ imaginary approx hOrig imag hi bad h1 localModels
  have pos : 0 < (Module.finrank ℚ F : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F))
  by_cases ne : bad.Nonempty
  · obtain ⟨γ₀,hγ₀⟩ := ne
    let reps := bad.image (orbitEmbedding σ₀)
    obtain ⟨card,sep,away,_⟩ := Q484.CompareFull.galoisReps σ₀ imag hi bad h1
    have other : ∀ σ ∈ reps, σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
      intro σ hσ
      constructor
      · intro eq
        rw [eq] at hσ
        exact away (Or.inl hσ)
      · intro eq
        rw [eq] at hσ
        exact away (Or.inr hσ)
    let orbit : ↥bad → (F →ₐ[ℚ] ℂ) := fun γ => orbitEmbedding σ₀ γ.val
    have inj : Function.Injective orbit := fun _ _ h =>
      Subtype.ext (orbitEmbedding_injective (F := B) σ₀ h)
    letI : Nonempty ↥bad := ⟨⟨γ₀,hγ₀⟩⟩
    let orient := fun σ : F →ₐ[ℚ] ℂ => if σ ∈ reps then σ else conjEmbedding σ
    let src := fun σ : F →ₐ[ℚ] ℂ => if represented reps σ then Function.invFun orbit (orient σ)
      else (⟨γ₀,hγ₀⟩ : ↥bad)
    have paired (σ) (hσ : represented reps σ) : src (conjEmbedding σ) = src σ := by
      have ho : orient (conjEmbedding σ) = orient σ := by
        by_cases h : σ ∈ reps
        · have hout : conjEmbedding σ ∉ reps := sep σ h
          simp only [orient,ite_eq_left h,ite_eq_right hout,conjEmbedding_twice]
        · simp only [orient,ite_eq_right h,ite_eq_left (Or.resolve_left hσ h)]
      simp only [src,ite_eq_left hσ,ite_eq_left (represented_stable reps σ hσ),ho]
    have recover (σ) (hσ : σ ∈ reps) : orbitEmbedding σ₀ (src σ).val = σ := by
      obtain ⟨γ,hγ,eγ⟩ := Finset.mem_image.mp hσ
      have eq : orbit ⟨γ,hγ⟩ = σ := eγ
      change orbit (src σ) = σ
      have repσ : represented reps σ := Or.inl hσ
      simp only [src,ite_eq_left repσ,orient,ite_eq_left hσ]
      rw [← eq, Function.leftInverse_invFun inj ⟨γ,hγ⟩]
    choose core rep copies rank Y spec using fun γ : ↥bad => localModels γ.val γ.property
    apply lt_of_not_ge
    intro lower
    have weight : (D j : ℝ)^(-α) ≤ ∑ _σ ∈ reps, (2 : ℝ) / (Module.finrank ℚ F : ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,show reps.card = bad.card from card]
      exact (le_div_iff₀ pos).mpr (by linarith only [lower, Nat.cast_nonneg (α := ℝ) bad.card])
    unfold n4ComplexAt at exclude
    try dsimp only at exclude
    refine exclude F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height
      σ₀ imaginary approx reps sep other weight hOrig (core ∘ src) (rep ∘ src)
      (copies ∘ src) (rank ∘ src) ?_ (fun σ => (spec (src σ)).1) (Y ∘ src) ?_
      (fun σ _ => (spec (src σ)).2.2)
    · intro σ hσ
      simp [Function.comp_apply, paired σ hσ]
    · intro σ hσ
      have err := (spec (src σ)).2.1
      rw [recover σ hσ] at err
      exact err
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.card_empty, Nat.cast_zero]
    exact mul_pos (Real.rpow_pos_of_pos hD _) pos

#print axioms n3MovingOrbitLocalModels
end Q484.Unnumbered20
