import Q484.Unnumbered20.FirstVariableSamplesN6
namespace Q484.Unnumbered
open Q484.TraceComplex Q484.Local
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

theorem firstVariablePriceN6 {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (e : ℕ) (C : ℝ)
    (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    ∀ (power : ℕ) (slack fraction gain : ℕ → ℝ),
    slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201) →
    fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹) →
    Tendsto gain atTop atTop → ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * D j ^ (2*α)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (samples i j)) (H : ℝ)
    (terms factors : ℕ) (B : ℝ) (L : Fin factors → ℝ)
    (cost : normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ((terms : ℝ) * (B * ∏ r, L r))) ≤ H)
    (expand : ∀ i j, ∃ (coef : Fin terms → F) (z : Fin terms → Fin factors → F),
      samples i j = ∑ a, coef a * ∏ r, z a r ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) a, ‖σ (coef a)‖ ≤ B) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) a r, ‖σ (z a r)‖ ≤ L r)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (approx : let X : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => σ₀ (readMatrix samples z))
      let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
      ‖X - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (hOrig : H ≤ (M j:ℝ) * radius^C) (hw₀ : (D j)^(-α) ≤ w)
    (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ σ, represented reps σ →
      core (conjEmbedding σ) = core σ ∧ rep (conjEmbedding σ) = rep σ ∧
      copies (conjEmbedding σ) = copies σ ∧ rank (conjEmbedding σ) = rank σ)
    (shape : ∀ σ,
      let A := copies σ
      let I := rep σ
      let H := core σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
      gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
      (rank σ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j)
    (model : ∀ σ, σ ∈ reps →
      RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ (copies σ)
        (rank σ) cap ((2 : ℝ)^(-scale)) (samples.map σ)), False := by
  intro power slack fraction gain hs hf hg
  filter_upwards [firstVariableSamplesN6 hm hd hr hl hk ha ha1 e C ext priced flat
    power slack fraction gain hs hf hg] with j hj
  try dsimp only
  intro F instF nf m n N ℓ hfield hdim0 hwidth fw samples G hG clear
    H terms factors B L cost expand σ₀ hne approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model
  have height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (samples i j)‖) ≤ H := by
    intro σ i j
    obtain ⟨coef,z,eq,hc,hz⟩ := expand i j
    apply le_trans _ cost
    refine add_le_add le_rfl ?_
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    apply max_le_max le_rfl
    rw [eq,map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin terms, B * ∏ r, L r := by
        apply Finset.sum_le_sum
        intro a _
        rw [map_mul,map_prod,norm_mul,norm_prod]
        have hp (s : Finset (Fin factors)) :
            (∏ r ∈ s, ‖σ (z a r)‖) ≤ ∏ r ∈ s, L r := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert r s hr ih =>
            rw [Finset.prod_insert hr, Finset.prod_insert hr]
            exact mul_le_mul (hz σ a r) ih (by positivity)
              ((norm_nonneg _).trans (hz σ a r))
        exact mul_le_mul (hc σ a) (hp Finset.univ)
          (by positivity) ((norm_nonneg _).trans (hc σ a))
      _ = _ := by simp
  exact hj F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height σ₀ hne
    approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model

#print axioms firstVariablePriceN6
end Q484.Unnumbered
