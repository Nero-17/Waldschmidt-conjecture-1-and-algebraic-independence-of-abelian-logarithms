import Q484.TraceFull.OnePlace
import Q484.Local.MaximalDen

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open Q484.Smooth Q484.Local
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 4000000 in
theorem pack1431_onePlace [Nonempty U] [Nonempty V] (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix U V F)
    (sample : Ideal (𝓞 F) → L → Matrix U V F)
    (P R B C : ℝ) (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v (j : (Fin t → U) × (Fin t → V)),
      ‖(∏ k, embed v (original (j.1 k) (j.2 k))) -
        ∑ i, coeff v i * ∏ k, embed v (sample v.val i (j.1 k) (j.2 k))‖ ≤
      (2 : ℝ) ^ (-P))
    (p : ℕ) [Fact p.Prime] (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hp0 : Real.logb 2 p ≤ P / 3)
    (hw : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (H₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (budget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (target : Matrix U V ℝ) (reference : ((Fin t → U) × (Fin t → V)) → ℝ)
    (href : ∀ j, reference j = ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r s, ‖(target r s : ℂ)‖ ≤ 1)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ (U × V)) (hz₀ : ∀ i j, Z₀ (i,j) = (target i j : ℂ))
    (u a₀ : ℝ) (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (1 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀) ^ t) ≤ a₀)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (H : ℝ)
    (sizes : ∀ (v : ↥places) (i : L), ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧
      (∀ r s, IdealClears D (sample v.val i r s)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm D / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v.val i r s)‖) ≤ H)
    (cost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * H ≤ P * R ^ (B - 1))
    (coord : U → V → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      coord r s (X v.val i σ) = σ (sample v.val i r s))
    (frobenius : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ =
      ‖(WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 (X v i σ)) :
        EuclideanSpace ℂ (U × V))‖)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H) ≤ P * R ^ (B - 1))
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ B / 2))
    (D : ℝ) (hD : B + C + 3 < D)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))) :
    TraceConclusion q t places P R B C u a₀ good coord Y reference := by
  let den := fun (v : ↥places) (i : L) =>
    maximalDen (fun z : U × V => sample v.val i z.1 z.2)
  have hneD : ∀ v i, den v i ≠ ⊥ := by
    intro v i
    obtain ⟨d,hd,hclear,_⟩ := sizes v i
    exact maximalDen_ne_bot hd (fun z => hclear z.1 z.2)
  have clear : ∀ (v : ↥places) i r s, IdealClears (den v i) (sample v.val i r s) :=
    fun v i r s => maximalDen_clears (fun z : U × V => sample v.val i z.1 z.2) (r,s)
  have height : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v.val i r s)‖) ≤ H := by
    intro v i σ r s
    obtain ⟨d,hd,hclear,hsize'⟩ := sizes v i
    have hm : normalizedLogNorm (den v i) ≤ normalizedLogNorm d :=
      maximalDen_logNorm_le hd (fun z => hclear z.1 z.2)
    exact (add_le_add (div_le_div_of_nonneg_right hm
      (Real.log_pos (by norm_num : (1 : ℝ) < 2 )).le) le_rfl).trans (hsize' σ r s)
  have hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ H := by
    intro v i
    obtain ⟨r⟩ := ‹Nonempty U›
    obtain ⟨s⟩ := ‹Nonempty V›
    refine le_trans (le_add_of_nonneg_right ?_) (height v i σ₀ r s)
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  let a := Real.logb 2 (1 + (places.card : ℝ) * Fintype.card L)
  have hpow : (2 : ℝ) ^ a = 1 + (places.card : ℝ) * Fintype.card L :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity)
  have hn : (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a := by
    rw [hpow]
    exact le_add_of_nonneg_left zero_le_one
  have hsz : a + 1 + u ^ 390 ≤ P * R ^ B / 2 := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
    rw [show a + 1 + u ^ 390 = (1 + u ^ 390) + a by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), hpow]
    exact packed
  refine onePlaceTrace fw q t places hs K embed hdense ultra prime hprime compat
    (fun j => ∏ k, original (j.1 k) (j.2 k))
    (fun v i j => ∏ k, sample v i (j.1 k) (j.2 k))
    P R B C hp hr hC hq htwo coeff ?_ p hn0 hover hnorm hint hunit w hp0 hw
    original (fun _ => rfl) origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne
    target reference href hentry X₀ hx₀ Z₀ hz₀ u a₀ approx charge good hconj hweight
    (fun v => sample v.val) H den hneD clear height hH (fun _ _ _ _ => rfl)
    cost coord hc X site frobenius hsize a hn hsz D hD Y he
  intro v j
  simpa only [map_prod] using hfit v j


end Q484.TraceFull
