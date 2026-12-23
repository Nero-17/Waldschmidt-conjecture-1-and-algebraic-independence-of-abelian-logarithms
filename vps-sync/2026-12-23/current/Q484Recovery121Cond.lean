import JPath1431OnePlace
import JWord1450FractionCost
namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open Q484.Smooth Q484.Local
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem recovery121_word_family [Nonempty U] {A J : Type} (places : Finset (Ideal (𝓞 F)))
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
    (hcfs : ∀ v ∈ places, ∀ i r, r ∈ s → ∃ b c : 𝓞 F, algebraMap (𝓞 F) F c ≠ 0 ∧ baseDen ≤ Ideal.span {c} ∧
      algebraMap (𝓞 F) F c * coeffs v i r = algebraMap (𝓞 F) F b ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h)
    (hcorr : ∀ v ∈ places, ∀ i r j, ∃ b c : 𝓞 F, algebraMap (𝓞 F) F c ≠ 0 ∧ baseDen ≤ Ideal.span {c} ∧
      algebraMap (𝓞 F) F c * corr v i r j = algebraMap (𝓞 F) F b ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h) :
    let sample := fun v i => (∑ r ∈ s, coeffs v i r • ((digits v i r).map letters).prod) + corr v i
    let H := ((m + 2 : ℕ) : ℝ) * d + (a + ((m + 2 : ℕ) : ℝ) * h)
    ∀ v ∈ places, ∀ i, ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧
      (∀ r c, IdealClears G (sample v i r c)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) r c, normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v i r c)‖) ≤ H := by
  intro sample H v hv i
  exact word1450_fraction_cost letters s (coeffs v i) (digits v i) (corr v i)
    m (hlen v hv i) baseDen hneD d a h ha hh hd hk hl (hcfs v hv i) (hcorr v hv i)

set_option maxHeartbeats 4000000 in
theorem recovery121_uniform_path [Nonempty U] [Nonempty V] (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix U V F)
    (sample : Ideal (𝓞 F) → L → Matrix U V F)
    (P R b C : ℝ) (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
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
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hwgt : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((reps v i).card : ℝ))
    {α β : Type} (baseDen : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : ↥places → L → U × V → Finset β) (len : β → ℕ)
    (factors : ↥places → L → U × V → (j : β) → Fin (len j) → F)
    (m : ℕ) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ d * Real.log 2)
    (hk : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, len j ≤ m)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, sample v.val i r c =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (hfield : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ P * R ^ b)
    (hprec : (q : ℝ) ≤ P * R ^ b)
    (hden : (t : ℝ) * ((m : ℝ) * s.card * d) ≤ P * R ^ b)
    (harch : (t : ℝ) * (a + (m : ℝ) * h) ≤ P * R ^ b)
    (coord : U → V → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      coord r s (X v.val i σ) = σ (sample v.val i r s))
    (frobenius : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ =
      ‖(WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 (X v i σ)) :
        EuclideanSpace ℂ (U × V))‖)
    (hemb : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) ≤ P * R ^ b)
    (htensor : Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) ≤ P * R ^ b)
    (hgrid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) *
      (2 : ℝ)^((m : ℝ) * s.card * d + (a + (m : ℝ) * h))) ≤ P * R ^ b)
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ (b + 2) / 2))
    (D : ℝ) (hD : b + 2 + C + 3 < D)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i ∪ (reps v i).image conjEmbedding →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))) :
    (∃ B : ℝ, 0 < B ∧ ∀ v : ↥places, ∀ i : L, ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧
      (∀ r c, IdealClears G (sample v.val i r c)) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) r c, normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v.val i r c)‖) ≤ (m : ℝ) * s.card * d + (a + (m : ℝ) * h)) ∧
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        q + t * (normalizedLogNorm G / Real.log 2) +
        t * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) *
          (2 : ℝ)^((m : ℝ) * s.card * d + (a + (m : ℝ) * h))) +
        Real.logb 2 (2 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)^2 * Fintype.card L)
          ≤ P * R ^ (B - 1)) ∧
    TraceConclusion q t places P R (b + 2) C u a₀
      (fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding) coord Y reference := by
  constructor
  · have hR : 0 < R := by linarith
    refine ⟨max 1 (b + 4), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro v i
    obtain ⟨hG,hclear,hn,hheight⟩ := path1431_cost baseDen s (paths v i) len (factors v i)
      m d a h ha hh hneD hd (hk v i) (hlen v i) (hf v i) (hx v i)
    refine ⟨_,hG,?_,?_,?_⟩
    · intro r c
      rw [hsample v i r c]
      exact hclear (r,c)
    · intro σ r c
      rw [hsample v i r c]
      exact hheight σ (r,c)
    have hcnt : Real.logb 2 (2 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)^2 * Fintype.card L)
        ≤ P * R ^ b + P * R ^ b + P * R ^ (b + 2) / 2 := by
      apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).2
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      have hh' := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
        (by positivity : 0 < 1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ))).1 hemb
      have hp' : (1:ℝ) ≤ places.card := by exact_mod_cast Finset.card_pos.mpr ⟨v.val,v.property⟩
      have hu : (2:ℝ) ≤ (2:ℝ) ^ (1 + u ^ 390) := by
        calc
          _ = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (mul_le_mul (mul_le_mul hh' hh' (by positivity) (by positivity))
        (le_trans (mul_le_mul hu (add_le_add (le_refl (1:ℝ))
          (le_mul_of_one_le_left (Nat.cast_nonneg (Fintype.card L)) hp')) (by positivity) (by positivity)) packed)
        (by positivity) (by positivity))
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hbase : 0 ≤ P * R ^ b := by positivity
    have hmid : P * R ^ b ≤ P * R ^ (b + 2) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hp.le
    have hroom : 8 * (P * R ^ (b + 2)) ≤ P * R ^ (max 1 (b + 4) - 1) := by
      calc
        _ ≤ P * R ^ (b + 2) * R := by rw [mul_comm 8]; exact mul_le_mul_of_nonneg_left hr (by positivity)
        _ = P * R ^ (b + 2 + 1) := by rw [Real.rpow_add hR (b + 2) 1, Real.rpow_one, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (by linarith) (by linarith [le_max_right (1:ℝ) (b + 4)])) hp.le
    apply le_trans _ hroom
    linarith only [hcnt,hmid,hbase,hprec,hgrid,hfield,hden,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg t)]
  · exact path1431_onePlace fw q t places hs K embed hdense ultra prime hprime compat
      original sample P R b C hp hr hC hq htwo coeff hfit p hn0 hover hnorm hint hunit w hp0 hw
      origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne target reference href hentry
      X₀ hx₀ Z₀ hz₀ u a₀ approx charge reps hdis hwgt baseDen s paths len factors m d a h
      ha hh hneD hd hk hlen hf hx hsample hfield hprec hden harch coord hc X site frobenius
      hemb htensor hgrid packed D hD Y he
end Q484.TraceFull
