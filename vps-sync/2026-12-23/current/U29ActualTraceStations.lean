import U29ActualTraceWitness
import JActualAppStationTree
import Q484.Spectral.SampleTraceRound

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

open Q484.Perimeter Q484.OneEquation
open scoped Topology
set_option synthInstance.maxSize 4096

/-- The sequence parameters used by networkExclusion1939. The width is
supplied pointwise with the actual slice below, so we do not select a
family of trace inputs from an eventual universal assertion. -/
theorem u29_station_scales {seq degree : ℕ → ℕ} (paper : PaperScale seq degree)
    {k : ℕ} (hk₀ : 0 < k) (ex : ℝ) (hex : 0 < ex) :
    let U := fun i => (auxU k (seq i) : ℝ)
    let times := fun i => (auxU k (seq i))^100
    let D := fun i => (degree i : ℝ)
    (∀ᶠ i in atTop, (times i : ℝ) = U i ^ 100) ∧
    Tendsto U atTop atTop ∧
    (∀ᶠ i in atTop, 0 < seq i) ∧ 0 < ex ∧
    (∀ᶠ i in atTop, 1 < D i) ∧
    Tendsto (fun i => Real.log (U i) / Real.log (D i)) atTop (𝓝 0) ∧
    (∀ i, upperQ ex (seq i) (degree i) = ⌈(seq i : ℝ) * D i ^ (ex / 2)⌉₊) := by
  intro U times D
  have top : Tendsto D atTop atTop := tendsto_natCast_atTop_atTop.comp paper.D_top
  refine ⟨Eventually.of_forall (fun _ => Nat.cast_pow _ _),
    tendsto_natCast_atTop_atTop.comp ((U_top hk₀).comp paper.m_top),
    paper.m_top.eventually (eventually_gt_atTop 0),hex,
    top.eventually (eventually_gt_atTop 1),?_,fun _ => rfl⟩
  exact (((U_log k).comp_tendsto paper.m_top).trans paper.log_R).tendsto_div_nhds_zero

/-- The same trace, model, coefficient lift and station streams give the
first error and the Euclidean station tree. Laurent coefficients, the
second error, the combined budget and the weighted chain remain external. -/
theorem u29_actual_trace_stations {seq degree : ℕ → ℕ} (paper : PaperScale seq degree)
    {k : ℕ} (hk₀ : 0 < k) (ex b C : ℝ) (growth cardF cardL : ℕ) (hex : 0 < ex) :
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
      (hrows : 0 < rows*ℓ) (hrowsU : ((rows*ℓ : ℕ) : ℝ) ≤ u)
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
      Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) ∧
      0 < width ∧ (t : ℝ) = u ^ 100 ∧ 40 ≤ u ∧
      ‖realToArray ref - realToArray G - traceVector Zpre‖ ≤ (2:ℝ)^(-(u^380)) ∧
      Function.Injective (chainPosition (rows*ℓ) u) ∧
      ∃ (inc : ChainSites (rows*ℓ) ↪ ChainSites (rows*ℓ))
        (y : ChainSites (rows*ℓ) → ℝ × ℝ),
        (∀ z, y (inc z) = chainPosition (rows*ℓ) u z) ∧
        TreeSpan y Set.univ (1 + 2 * ((Real.sqrt (1 + 4 * ((u^20)⁻¹)^2) - 1) / 2)) := by
  obtain ⟨_,top,_,_,_,_,_⟩ := u29_station_scales paper hk₀ ex hex
  obtain ⟨C₀,traces⟩ := u29_actual_trace_witness paper hk₀ ex b C growth cardF cardL
  refine ⟨C₀,?_⟩
  filter_upwards [traces,top.eventually (eventually_ge_atTop 40)] with j jointTrace h40
  intro stage t u q digits B P R F L I H fF nf fL fI dI fH dH n rows N ℓ A ρ hdim hrows hrowsU
  intro cap hcap hsize hu hstage fw places hs K fK embed hdense ultra prime hprime compat
  intro original samples hp hr hC hq coeff hfit p fp hn0 hover hnorm hint hunit w hp0 hw
  intro origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge
  intro reps hdis hwgt α β baseDen s paths len factors m d a h ha hh hneD hd hk hlen hf hx
  intro hsample hfield hprec hden harch hemb htensor hgrid packed D hD hpCard hdCard hlCard model
  intro good coord width ref
  obtain ⟨Y,lift,G,Zpre,stable,conj,exactY,close,hG,height,hv,herr,
      cap1,capB,capDigits,liftB,liftDigits,card⟩ :=
    jointTrace (F:=F) (L:=L) (I:=I) (H:=H) n rows N ℓ A ρ hdim cap hcap hsize hu hstage
      fw places hs K embed hdense ultra prime hprime compat original samples hp hr hC hq
      coeff hfit p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀
      budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      m d a h ha hh hneD hd hk hlen hf hx hsample hfield hprec hden harch hemb htensor
      hgrid packed D hD hpCard hdCard hlCard model
  have first : ‖realToArray ref - realToArray G - traceVector Zpre‖ ≤ (2:ℝ)^(-(u^380)) := by
    change ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ _
    rw [← realToArray_sub, ← realToArray_sub, realToArray_norm]
    exact herr
  exact ⟨Y,lift,G,Zpre,stable,conj,exactY,close,hG,height,hv,herr,cap1,capB,
    capDigits,liftB,liftDigits,card,hdim,Nat.cast_pow stage 100,h40,first,
    actualStationWitness29 hrows h40 hrowsU⟩

#print axioms u29_station_scales
#print axioms u29_actual_trace_stations
end Q484.Unnumbered20
