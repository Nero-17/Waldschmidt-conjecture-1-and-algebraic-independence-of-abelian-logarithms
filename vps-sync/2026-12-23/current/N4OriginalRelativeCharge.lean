import Q484.ExtensionsFull.Trace
import Q484.Local.MaximalDen
import Q484.Quant.DiscWidth
import Q484.TraceFull.AsymExtras
import Q484.TraceFull.AsymCharge
import Q484.TraceFull.Joint
import Q484.Criterion.StreamReal

open Filter Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout
open scoped NumberField Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem n4OriginalRelativeCharge {seq D : ℕ → ℕ} (paper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (e : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let u := (stage : ℝ)
    let t := stage^100
    let q := upperQ a (seq i) (D i)
    ∀ {F : Type} [Field F] [NumberField F] (m n N ℓ : ℕ),
    0 < n → 2^ℓ ≤ N → n * N^m ≤ 2^(stage/2) →
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (seq i : ℝ)^e →
    let U := Row m ℓ
    let V := Col n m N ℓ
    let reference := identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t
    ∀ (σ₀ : F →ₐ[ℚ] ℂ) (original : Matrix U V F) (G : Ideal (𝓞 F)) (H₀ : ℝ),
    G ≠ ⊥ → (∀ r s, IdealClears G (original r s)) →
    (∀ (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original r s)‖) ≤ H₀) →
    H₀ ≤ (seq i : ℝ) * smoothR (seq i)^c →
    Real.sqrt (∑ z : U × V, ‖σ₀ (original z.1 z.2) - stationIdentity z.1 z.2‖ ^ 2) ≤
      (2 : ℝ)^(-(u^400)) * Real.sqrt (∑ z : U × V, ‖stationIdentity z.1 z.2‖ ^ 2) →
    let origDen := maximalDen (fun z : U × V => original z.1 z.2)
    let target : Matrix U V ℝ := Matrix.of fun r s => (stationIdentity r s).re
    let X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V) :=
      fun σ => WithLp.toLp 2 (fun z => σ (original z.1 z.2))
    let Z₀ : EuclideanSpace ℂ (U × V) := WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
    origDen ≠ ⊥ ∧ (∀ r s, IdealClears origDen (original r s)) ∧
    (∀ (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original r s)‖) ≤ H₀) ∧
    normalizedLogNorm origDen / Real.log 2 ≤ H₀ ∧
    (∀ σ, ‖X₀ σ‖ ≤ Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀) ∧
    (∀ j, reference j = ∏ k, target (j.1 k) (j.2 k)) ∧
    (∀ r s, ‖(target r s : ℂ)‖ ≤ 1) ∧
    (∀ σ r s, X₀ σ (r,s) = σ (original r s)) ∧
    (∀ r s, Z₀ (r,s) = (target r s : ℂ)) ∧
    ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ)^(-(u^400)) * ‖Z₀‖ ∧
    Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
      (t * ((2 : ℝ)^(-(u^400)) * ‖Z₀‖) * (1 + (2 : ℝ)^(-(u^400)) * ‖Z₀‖)^t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ)^(-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (1 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀)^t) ≤ (2 : ℝ)^(-(u^390)) := by
  filter_upwards [asymCharge paper hk ha c e] with i charge
  intro stage u t q F fF nf m n N ℓ hn hN hgrid hfield U V reference
    σ₀ original G H₀ hG clear height hOrig relative origDen target X₀ Z₀
  obtain ⟨hbits,hpos,hwidth,_⟩ := disc_width hn hN hgrid
  let entries := fun z : U × V => original z.1 z.2
  have hclear (z : U × V) : IdealClears G (entries z) := clear z.1 z.2
  have hne0 : origDen ≠ ⊥ := maximalDen_ne_bot hG hclear
  have clear0 (r : U) (s : V) : IdealClears origDen (original r s) :=
    maximalDen_clears entries (r,s)
  have price : normalizedLogNorm origDen / Real.log 2 ≤ normalizedLogNorm G / Real.log 2 :=
    div_le_div_of_nonneg_right (maximalDen_logNorm_le hG hclear) (Real.log_nonneg (by norm_num))
  have height0 (σ : F →ₐ[ℚ] ℂ) (r : U) (s : V) :
      normalizedLogNorm origDen / Real.log 2 + Real.logb 2 (max 1 ‖σ (original r s)‖) ≤ H₀ :=
    (add_le_add price le_rfl).trans (height σ r s)
  have hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀ := by
    let r : U := fun _ _ => 0
    let s : V := fun _ => ⟨0,hpos⟩
    apply le_trans _ (height0 σ₀ r s)
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (le_max_left _ _))
      (Real.log_nonneg (by norm_num)))
  have hx₀ (σ : F →ₐ[ℚ] ℂ) (r : U) (s : V) : X₀ σ (r,s) = σ (original r s) := rfl
  have bound := (joint_sample original origDen hne0 clear0 H₀ height0 hH₀ X₀ hx₀).2
  have entry (r : U) (s : V) : (target r s : ℂ) = stationIdentity r s := by
    simp only [target,Matrix.of_apply,stationIdentity]
    split <;> simp
  have hentry (r : U) (s : V) : ‖(target r s : ℂ)‖ ≤ 1 := by
    rw [entry,stationIdentity]
    split <;> simp
  have href (j : (Fin t → U) × (Fin t → V)) :
      reference j = ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simpa only [reference,Function.comp_apply,entry] using stream_identity_prod j
  have approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ)^(-(u^400)) * ‖Z₀‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact relative
  refine ⟨hne0,clear0,height0,hH₀,bound,href,hentry,hx₀,fun r s => (entry r s).symm,approx,?_⟩
  exact charge (m*ℓ) (Fintype.card (sliceData n m N ℓ)) (Fintype.card (F →ₐ[ℚ] ℂ))
    H₀ Z₀ hbits hwidth (fieldExtras hfield) hOrig
    (fun r s => by
      change ‖stationIdentity r s‖ ≤ 1
      rw [← entry r s]
      exact hentry r s)

#print axioms n4OriginalRelativeCharge
end Q484.Unnumbered20
