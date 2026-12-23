import ABU23Trace
import U23LiftScale
import U23TripleCard
import U23ChosenModelFrob
import U23GoodConjugate
import Q484.Criterion.StreamReal

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

theorem u29_actual_trace_witness {seq degree : ℕ → ℕ} (paper : PaperScale seq degree)
    {k : ℕ} (hk₀ : 0 < k) (ex b C : ℝ) (growth cardF cardL : ℕ) :
    ∃ C₀ : ℕ, ∀ᶠ j in atTop,
    let stage := auxU k (seq j)
    let t := stage^100
    let u := (stage : ℝ)
    let q := upperQ ex (seq j) (degree j)
    let digits : ℕ := 2^stage
    let B := (2:ℝ)^(seq j ^ C₀)
    let P := precision ex (seq j) (degree j)
    let R := smoothR (seq j)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L]
      [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
      (n rows N ℓ A ρ : ℕ) (hdim : 0 < Fintype.card (sliceData n rows N ℓ))
      (cap : ℝ) (hcap : 1 ≤ cap) (hsize : cap ≤ (2:ℝ)^(seq j ^ growth))
      (hu : 2 ≤ u) (hstage : cardF + cardL + cardF ≤ stage)
      (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix (Row rows ℓ) (Col n rows N ℓ) F)
    (samples : Ideal (𝓞 F) → L → SliceArray n rows N ℓ F)
    (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v (j : (Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ))),
      ‖(∏ k, embed v (original (j.1 k) (j.2 k))) -
        ∑ i, coeff v i * ∏ k, embed v (readMatrix (samples v.val i) (j.1 k,j.2 k))‖ ≤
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
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Row rows ℓ) × (Col n rows N ℓ)))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Row rows ℓ) × (Col n rows N ℓ))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ)))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ)))) *
        (1 + Real.sqrt (Fintype.card ((Row rows ℓ) × (Col n rows N ℓ))) * (2 : ℝ)^H₀) ^ t) ≤ (2 : ℝ) ^ (-(u ^ 390)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hwgt : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((reps v i).card : ℝ))
    {α β : Type} (baseDen : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : ↥places → L → (Row rows ℓ) × (Col n rows N ℓ) → Finset β) (len : β → ℕ)
    (factors : ↥places → L → (Row rows ℓ) × (Col n rows N ℓ) → (j : β) → Fin (len j) → F)
    (m : ℕ) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ d * Real.log 2)
    (hk : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, len j ≤ m)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, readMatrix (samples v.val i) (r,c) =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (hfield : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ P * R ^ b)
    (hprec : (q : ℝ) ≤ P * R ^ b)
    (hden : (t : ℝ) * ((m : ℝ) * s.card * d) ≤ P * R ^ b)
    (harch : (t : ℝ) * (a + (m : ℝ) * h) ≤ P * R ^ b)
    (hemb : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) ≤ P * R ^ b)
    (htensor : Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → (Row rows ℓ)) × (Fin t → (Col n rows N ℓ))))) ≤ P * R ^ b)
    (hgrid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card ((Row rows ℓ) × (Col n rows N ℓ))) *
      (2 : ℝ)^((m : ℝ) * s.card * d + (a + (m : ℝ) * h))) ≤ P * R ^ b)
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ (b + 2) / 2))
    (D : ℝ) (hD : b + 2 + C + 3 < D)
    (hpCard : places.card ≤ Module.finrank ℚ F)
    (hdCard : Module.finrank ℚ F ≤ 2^(cardF * stage))
    (hlCard : Fintype.card L ≤ 2^(cardL * stage))
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RegisterModel H I n rows N ℓ A digits ρ B cap ((2:ℝ)^(-(P * R^(D+1))))
        ((samples v i).map σ)),
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let coord := stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead
    let width := Fintype.card (sliceData n rows N ℓ)
    let ref := identityPower (rows*ℓ) width t ∘ streamEntries (rows*ℓ) width t
    ∃ (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
      (lift : Ideal (𝓞 F) → L → F) (G Zpre : StationStreams (rows*ℓ) width t → ℝ),
      (∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ)) ∧
      (∀ v i σ r c, Y v i (conjEmbedding σ) r c = star (Y v i σ r c)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel H I n rows N ℓ A digits ρ B cap 0 (Y v i σ)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        ‖sliceVector ((samples v i).map σ) - sliceVector (Y v i σ)‖ ≤ (2:ℝ)^(-(P*R^D))) ∧
      (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
      (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2:ℝ)^(P*R^(b+2+C+2))) ∧
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)) = traceVector Zpre ∧
      frob (ref - G - Zpre) ≤ (2:ℝ)^(-(u^380)) ∧
      1 ≤ cap ∧ cap + 2 / (2:ℝ)^digits ≤ B ∧ cap ≤ 2^digits ∧
      (2:ℝ)^(P*R^(b+2+C+2)) + 2 / (2:ℝ)^digits ≤ B ∧
      (2:ℝ)^(P*R^(b+2+C+2)) ≤ 2^digits ∧
      Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) := by
  obtain ⟨C₀,scales⟩ := u23_lift_scale paper hk₀ ex b C growth
  refine ⟨C₀,?_⟩
  filter_upwards [scales] with j scale
  intro stage t u q digits B P R F L I H fF nf fL fI dI fH dH n rows N ℓ A ρ hdim
  intro cap hcap hsize hu hstage fw places hs K fK embed hdense ultra prime hprime compat
  intro original samples hp hr hC hq coeff hfit p fp hn0 hover hnorm hint hunit w hp0 hw
  intro origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge
  intro reps hdis hwgt α β baseDen s paths len factors m d a h ha hh hneD hd hk hlen hf hx
  intro hsample hfield hprec hden harch hemb htensor hgrid packed D hD hpCard hdCard hlCard model
  intro good coord width ref
  letI : Nonempty (Col n rows N ℓ) := ⟨fun _ => ⟨0,hdim⟩⟩
  have ht : 1 ≤ t := by
    have hstage' : 2 ≤ stage := by exact_mod_cast (show (2:ℝ) ≤ stage from hu)
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : stage ≠ 0))
  have hW : 0 ≤ (m:ℝ) * s.card * d + (a + (m:ℝ) * h) := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨r,hr'⟩
    · simp only [Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,zero_add]
      positivity
    have hn : 0 ≤ normalizedLogNorm (baseDen r) := by
      unfold normalizedLogNorm
      apply div_nonneg _ (by positivity)
      by_cases hz : Ideal.absNorm (baseDen r) = 0
      · simp [hz]
      exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
    have hd' : 0 ≤ d := nonneg_of_mul_nonneg_left (hn.trans (hd r hr'))
      (Real.log_pos (by norm_num : (1:ℝ) < 2))
    positivity
  obtain ⟨Y,chosen⟩ := u23_chosen_model_frob ht hp hr (by linarith only [hC,hD] : b ≤ D)
    hW hgrid places samples reps hdis model
  have stable (v) (_ : v ∈ places) (i : L) (σ) (hσ : good v i σ) :
      good v i (conjEmbedding σ) := by
    rcases Finset.mem_union.mp hσ with hσ'|hσ'
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hσ'))
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hσ'
    rw [conjEmbedding_twice]
    exact Finset.mem_union.mpr (.inl hτ)
  let target : Matrix (Row rows ℓ) (Col n rows N ℓ) ℝ :=
    Matrix.of fun r c => (stationIdentity r c).re
  have entry (r c) : (target r c : ℂ) = stationIdentity r c := by
    simp only [target, Matrix.of_apply, stationIdentity]
    split <;> simp
  have href (x : StationStreams (rows*ℓ) width t) :
      ref x = ∏ k, target (x.1 k) (x.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simpa only [ref, Function.comp_apply, entry] using stream_identity_prod x
  have unit (r c) : ‖(target r c : ℂ)‖ ≤ 1 := by
    rw [entry, stationIdentity]
    split <;> simp
  let sample := fun v i => Matrix.of fun r c => readMatrix (samples v i) (r,c)
  let read := stationRead (sliceRead n rows N ℓ)
  have site (v : ↥places) (i : L) (σ : F →ₐ[ℚ] ℂ) (r c) :
      read r c (sliceVector ((samples v.val i).map σ)) = σ (sample v.val i r c) := by
    unfold read
    rw [stationRead_sliceRead]
    rfl
  have normEq (v) (_ : v ∈ places) (i : L) (σ : F →ₐ[ℚ] ℂ) :
      ‖sliceVector ((samples v i).map σ)‖ =
      ‖(WithLp.toLp 2 (fun x : ReadIndex n rows N ℓ =>
        read x.1 x.2 (sliceVector ((samples v i).map σ))) :
        EuclideanSpace ℂ (ReadIndex n rows N ℓ))‖ := by
    simp only [read, stationRead_sliceRead, Prod.mk.eta]
  have conj (v) (hv : v ∈ places) (i : L) (σ) (hσ : good v i σ) (r c) :
      read r c (sliceVector (Y v i (conjEmbedding σ))) =
        star (read r c (sliceVector (Y v i σ))) := by
    unfold read stationRead
    simp only [sliceRead_apply, (chosen v hv i σ hσ).2.2.1]
  obtain ⟨lift,G,Zpre,hG,hl,hv,herr⟩ := abu23_trace fw q t places hs K embed hdense
    ultra prime hprime compat original sample P R b C hp hr hC hq coeff hfit p hn0 hover
    hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne target ref
    href unit X₀ hx₀ Z₀ (fun r c => (hz₀ r c).trans (entry r c).symm) u approx charge
    reps hdis hwgt baseDen s paths len factors m d a h ha hh hneD hd hk hlen hf hx
    hsample hfield hprec hden harch read stationRead_sliceRead_norm
    (fun v i σ => sliceVector ((samples v i).map σ)) site normEq hemb htensor hgrid packed
    D hD (fun v i σ => sliceVector (Y v i σ))
    (fun v hmem i σ hσ => (chosen v hmem i σ hσ).2.1) conj hu
  obtain ⟨W,globalConj,agree,_,exactModel,oriented⟩ :=
    u23_good_conjugate (H:=H) (I:=I) n rows N ℓ A digits ρ t B cap places reps Y lift
      (fun v hmem i σ hσ => (chosen v hmem i σ hσ).2.2.1)
      (fun v hmem i σ hσ => (chosen v hmem i σ hσ).1)
  obtain ⟨capBound,multBound,multDigits,_⟩ := scale
  obtain ⟨capB,capDigits⟩ := capBound cap hsize
  refine ⟨W,lift,G,Zpre,stable,globalConj,exactModel,?_,hG,hl,?_,herr,hcap,capB,
    capDigits,multBound,multDigits,u23_triple_card F L places stage cardF cardL
      hpCard hdCard hlCard hstage⟩
  · intro v hmem i σ hσ
    rw [agree v hmem i σ hσ]
    exact (chosen v hmem i σ hσ).2.1
  · refine oriented.trans (Eq.trans ?_ hv)
    refine Finset.sum_congr rfl fun v hmem => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun σ hσ => ?_
    have hread := (chosen v hmem i σ (Finset.mem_filter.mp hσ).2).2.2.2
    apply congrArg (fun z => σ (lift v i) • z)
    ext x : 1
    change (∏ k, coord (x.1 k) (x.2 k) (fun ab => Y v i σ ab.1 ab.2)) =
      ∏ k, read (x.1 k) (x.2 k) (sliceVector (Y v i σ))
    refine Finset.prod_congr rfl fun k _ => ?_
    exact (hread (x.1 k) (x.2 k)).symm

#print axioms u29_actual_trace_witness
end Q484.Unnumbered20
