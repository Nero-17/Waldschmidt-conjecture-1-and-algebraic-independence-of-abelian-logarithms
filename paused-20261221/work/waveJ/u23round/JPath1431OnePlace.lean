import JPath1431Cost
import JPath1431Weight
import JPack1431OnePlace

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open Q484.Smooth Q484.Local
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem path1431_filter_transfer {T : Type} [Fintype T]
    (P : T → Prop) (d e : DecidablePred P) (x : ℝ)
    (h : x ≤ ((@Finset.filter T P d Finset.univ).card : ℝ)) :
    x ≤ ((@Finset.filter T P e Finset.univ).card : ℝ) := by
  have hde : d = e := Subsingleton.elim _ _
  subst e
  exact h

set_option maxHeartbeats 4000000 in
theorem path1431_onePlace [Nonempty U] [Nonempty V] (fw : Q484.Local.complexBallApproximation F)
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
    TraceConclusion q t places P R (b + 2) C u a₀
      (fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding) coord Y reference := by
  let H := (m : ℝ) * s.card * d + (a + (m : ℝ) * h)
  have hR : 0 < R := by linarith
  have hbase : 0 ≤ P * R ^ b := by positivity
  have hroom : 4 * (P * R ^ b) ≤ P * R ^ (b + 2 - 1) := by
    rw [show b + 2 - 1 = b + 1 by ring, Real.rpow_add hR, Real.rpow_one,
      ← mul_assoc P (R ^ b) R, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hbase
  refine pack1431_onePlace fw q t places hs K embed hdense ultra prime hprime compat
    original sample P R (b + 2) C hp hr hC hq htwo coeff hfit p hn0 hover hnorm hint hunit w hp0 hw
    origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne target reference href hentry
    X₀ hx₀ Z₀ hz₀ u a₀ approx charge
    (fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding)
    (fun v hv i => (path1431_weight (reps v i) (hdis v hv i) R C (hwgt v hv i)).1)
    (fun v hv i => path1431_filter_transfer
      (fun σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding) _ _ _
      (path1431_weight (reps v i) (hdis v hv i) R C (hwgt v hv i)).2)
    H ?_ ?_ coord hc X site frobenius ?_ packed D hD Y he
  · intro v i
    let M := fun z : U × V => ∑ j ∈ paths v i z, ∏ k, factors v i z j k
    obtain ⟨hD',hclear,_,hheight⟩ := path1431_cost baseDen s (paths v i) len (factors v i)
      m d a h ha hh hneD hd (hk v i) (hlen v i) (hf v i) (hx v i)
    refine ⟨maximalDen M,hD',?_,?_⟩
    · intro r c
      rw [hsample v i r c]
      exact hclear (r,c)
    · intro σ r c
      rw [hsample v i r c]
      exact hheight σ (r,c)
  · apply le_trans _ hroom
    dsimp only [H]
    linarith only [hfield,hprec,hden,harch]
  · apply le_trans _ hroom
    dsimp only [H]
    linarith only [hemb,htensor,hgrid,hbase]
end Q484.TraceFull
