import JWord1450Cost
import JPack1431OnePlace

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open Q484.Smooth Q484.Local
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 4000000 in
theorem word1450_trace [Nonempty U] {A J : Type} (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix U U F)
    (letters : J → Matrix U U F) (s : Finset A)
    (coeffs : Ideal (𝓞 F) → L → A → F)
    (digits : Ideal (𝓞 F) → L → A → List J)
    (corr : Ideal (𝓞 F) → L → Matrix U U F)
    (m : ℕ) (hlen : ∀ v ∈ places, ∀ i r, r ∈ s → (digits v i r).length ≤ m)
    (baseDen : Ideal (𝓞 F)) (hneD : baseDen ≠ ⊥) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hd : normalizedLogNorm baseDen ≤ d * Real.log 2)
    (hk : ((1 + s.card * (Fintype.card U) ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ a)
    (hl : ∀ l i j, IdealClears baseDen (letters l i j) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (letters l i j)‖ ≤ (2 : ℝ) ^ h)
    (hcfs : ∀ v ∈ places, ∀ i r, r ∈ s → IdealClears baseDen (coeffs v i r) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (coeffs v i r)‖ ≤ (2 : ℝ) ^ h)
    (hcorr : ∀ v ∈ places, ∀ i r c, IdealClears baseDen (corr v i r c) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (corr v i r c)‖ ≤ (2 : ℝ) ^ h) :
    let sample := fun v i => (∑ r ∈ s, coeffs v i r • ((digits v i r).map letters).prod) + corr v i
    let H := ((m + 2 : ℕ) : ℝ) * d + (a + ((m + 2 : ℕ) : ℝ) * h)
    ∀
    (P R B C : ℝ) (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v (j : (Fin t → U) × (Fin t → U)),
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
    (target : Matrix U U ℝ) (reference : ((Fin t → U) × (Fin t → U)) → ℝ)
    (href : ∀ j, reference j = ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r s, ‖(target r s : ℂ)‖ ≤ 1)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × U))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ (U × U)) (hz₀ : ∀ i j, Z₀ (i,j) = (target i j : ℂ))
    (u a₀ : ℝ) (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → U))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → U))) *
        (1 + Real.sqrt (Fintype.card (U × U)) * (2 : ℝ)^H₀) ^ t) ≤ a₀)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (cost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * H ≤ P * R ^ (B - 1))
    (coord : U → U → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      coord r s (X v.val i σ) = σ (sample v.val i r s))
    (frobenius : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ =
      ‖(WithLp.toLp 2 (fun j : U × U => coord j.1 j.2 (X v i σ)) :
        EuclideanSpace ℂ (U × U))‖)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → U)))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × U)) * (2 : ℝ)^H) ≤ P * R ^ (B - 1))
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ B / 2))
    (D : ℝ) (hD : B + C + 3 < D)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))),
    TraceConclusion q t places P R B C u a₀ good coord Y reference := by
  intro sample H P R B C hp hr hC hq htwo coeff hfit p hpprime hn0 hover hnorm hint hunit w hp0 hw
    origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne target reference href hentry X₀ hx₀ Z₀ hz₀
    u a₀ approx charge good hconj hweight cost coord hc X site frobenius hsize packed D hD Y he
  refine pack1431_onePlace fw q t places hs K embed hdense ultra prime hprime compat
    original sample P R B C hp hr hC hq htwo coeff hfit p hn0 hover hnorm hint hunit w hp0 hw
    origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne target reference href hentry
    X₀ hx₀ Z₀ hz₀ u a₀ approx charge good hconj hweight H ?_ cost coord hc X site frobenius
    hsize packed D hD Y he
  intro v i
  exact word1450_cost letters s (coeffs v.val i) (digits v.val i) (corr v.val i)
    m (hlen v.val v.property i) baseDen hneD d a h ha hh hd hk hl
    (hcfs v.val v.property i) (hcorr v.val v.property i)
end Q484.TraceFull
