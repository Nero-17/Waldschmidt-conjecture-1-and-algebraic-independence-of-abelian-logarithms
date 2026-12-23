import Q484.TraceFull.Two
import JPath1431OnePlace
namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open Q484.Smooth Q484.Local
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem preTraceApply {I J : Type*} [Fintype J] (s : Finset I)
    (f : I → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

private theorem u23_gap (u : ℝ) (hu : 2 ≤ u) :
    (2 : ℝ) ^ (-(u ^ 390)) + (2 : ℝ) ^ (-(u ^ 390)) ≤ (2 : ℝ) ^ (-(u ^ 380)) := by
  have hu1 : 1 ≤ u := one_le_two.trans hu
  have hp : 1 ≤ u ^ 380 := one_le_pow₀ hu1
  have hpw : u ^ 380 + 1 ≤ u ^ 390 := calc
    _ ≤ u ^ 380 + u ^ 380 := add_le_add le_rfl hp
    _ = u ^ 380 * 2 := (mul_two _).symm
    _ ≤ u ^ 380 * u := mul_le_mul_of_nonneg_left hu (zero_le_one.trans hp)
    _ = u ^ 381 := (pow_succ u 380).symm
    _ ≤ u ^ 390 := pow_le_pow_right₀ hu1 (by decide)
  rw [← two_mul]
  calc
    _ = (2 : ℝ) ^ (1 + -(u ^ 390)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hpw])

private theorem u23_real (places : Finset (Ideal (𝓞 F))) (t : ℕ)
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (coord : U → V → Z →L[ℂ] ℂ) (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (hy : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i ∪ (reps v i).image conjEmbedding →
      ∀ r c, coord r c (Y v i (conjEmbedding σ)) = star (coord r c (Y v i σ)))
    (lift : Ideal (𝓞 F) → L → F) :
    ∃ Zpre : ((Fin t → U) × (Fin t → V)) → ℝ,
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter
        (fun σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding),
          σ (lift v i) • sampleTensorFrob coord t (Y v i σ)) = traceVector Zpre := by
  let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
  let S := ∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
    σ (lift v i) • sampleTensorFrob coord t (Y v i σ)
  let Zpre := fun j => (S j).re
  have hreal : S = traceVector Zpre := by
    ext j : 1
    change S j = ((S j).re : ℂ)
    have hs' : star (S j) = S j := by
      simp only [S, preTraceApply, star_sum]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i _ => ?_
      have stable : ∀ σ, good v i σ → good v i (conjEmbedding σ) := by
        intro σ hσ
        rcases Finset.mem_union.mp hσ with h|h
        · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))
        · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp h
          rw [conjEmbedding_twice]
          exact Finset.mem_union.mpr (.inl hτ)
      refine Finset.sum_bij (fun σ _ => conjEmbedding σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable σ (Finset.mem_filter.mp hσ).2⟩
      · intro σ _ τ _ h
        exact (conjEmbedding_involutive F).injective h
      · intro σ hσ
        exact ⟨conjEmbedding σ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, stable σ (Finset.mem_filter.mp hσ).2⟩, conjEmbedding_twice σ⟩
      · intro σ hσ
        change star (σ (lift v i) * ∏ k, coord (j.1 k) (j.2 k) (Y v i σ)) =
          conjEmbedding σ (lift v i) * ∏ k, coord (j.1 k) (j.2 k) (Y v i (conjEmbedding σ))
        simp only [conjEmbedding_apply, star_mul, star_prod, hy v hv i σ (Finset.mem_filter.mp hσ).2] <;> first | rfl | exact mul_comm _ _
    have hi := congrArg Complex.im hs'
    change -(S j).im = (S j).im at hi
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      linarith only [hi]
  exact ⟨Zpre,hreal⟩

set_option maxHeartbeats 4000000 in
theorem abu23_trace [Nonempty U] [Nonempty V] (fw : Q484.Local.complexBallApproximation F)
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
    (u : ℝ) (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (1 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀) ^ t) ≤ (2 : ℝ) ^ (-(u ^ 390)))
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
        ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D)))
    (hy : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i ∪ (reps v i).image conjEmbedding →
      ∀ r c, coord r c (Y v i (conjEmbedding σ)) = star (coord r c (Y v i σ)))
    (hu : 2 ≤ u) :
    ∃ (lift : Ideal (𝓞 F) → L → F) (G Zpre : ((Fin t → U) × (Fin t → V)) → ℝ),
      (∀ j, ∃ n : ℤ, G j = 2 ^ q * (n : ℝ)) ∧
      (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
        (fun σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding),
        ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (P * R ^ (b + 2 + C + 2))) ∧
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter
        (fun σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding),
          σ (lift v i) • sampleTensorFrob coord t (Y v i σ)) = traceVector Zpre ∧
      frob (reference - G - Zpre) ≤ (2 : ℝ) ^ (-(u ^ 380)) := by
  have htwo := two_norm p q places K embed hover hnorm hunit
  obtain ⟨lift,G,hl,hG,heval⟩ := path1431_onePlace fw q t places hs K embed hdense ultra prime hprime compat
      original sample P R b C hp hr hC hq htwo coeff hfit p hn0 hover hnorm hint hunit w hp0 hw
      origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne target reference href hentry
      X₀ hx₀ Z₀ hz₀ u ((2 : ℝ) ^ (-(u ^ 390))) approx charge reps hdis hwgt baseDen s paths len factors m d a h ha hh
      hneD hd hk hlen hf hx hsample hfield hprec hden harch coord hc X site frobenius hemb
      htensor hgrid packed D hD Y he
  obtain ⟨Zpre,hreal⟩ := u23_real places t reps coord Y hy lift
  refine ⟨lift,G,Zpre,hG,?_,hreal,?_⟩
  · intro v hv i σ hσ
    apply hl v hv i σ
    simpa only [Finset.mem_filter] using hσ
  have hz := heval Zpre
  have hrealAux : (∑ v ∈ places, ∑ i : L, ∑ σ ∈
      @Finset.filter (F →ₐ[ℚ] ℂ)
        (fun σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding)
        (fun _ => Classical.propDecidable _) Finset.univ,
      σ (lift v i) • sampleTensorFrob coord t (Y v i σ)) = traceVector Zpre := by
    refine Eq.trans ?_ hreal
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext σ
    simp only [Finset.mem_filter]
  rw [hrealAux, sub_self, norm_zero, add_zero] at hz
  rw [sub_right_comm reference G Zpre]
  exact hz.trans (u23_gap u hu)
end Q484.TraceFull
