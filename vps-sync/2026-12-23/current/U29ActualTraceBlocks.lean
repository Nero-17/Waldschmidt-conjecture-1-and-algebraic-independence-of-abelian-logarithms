import U29ActualTraceWitness
import Q484.ExtensionsFull.Extract

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

section
variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

/-- A single family of repeated blocks, indexed by the actual place,
sample and embedding. Its readout uses the original trace coefficients. -/
def U29TraceBlocks : Prop :=
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  let State := Fin A × (I × H)
  let Endpt := EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))
  let coord := stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead
  ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (change : T → ℕ → Fin 2 → Matrix State State ℂ)
    (right : T → Matrix State Endpt ℂ)
    (left : T → Matrix Endpt State ℂ),
    let read := fun z : T => fun j : SliceSlot n rows N ℓ =>
      (left z * gaugeProduct (fun i =>
        let letter := chainLetter (sliceWord n rows N ℓ j) i
        assignedBlocks (repeatedInput I (blocks z i letter)) + change z i letter) (rows*ℓ) *
        right z) (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j)
    (∀ z j b a i l, EntryRange digits B (blocks z j b a i l)) ∧
    (∀ z j b, (change z j b).rank ≤ ρ) ∧
    (∀ z j b i l, ‖change z j b i l‖ ≤ cap) ∧
    (∀ z i l, EntryRange digits B (right z i l)) ∧
    (∀ z i l, EntryRange digits B (left z i l)) ∧
    (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
      read z j = Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
    (∑ v ∈ places.attach, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v.val i),
      σ (lift v.val i) • sampleTensorFrob coord t (read (v,i,σ))) = traceVector Zpre

theorem u29_trace_blocks_of_exact
    (hcap : 1 ≤ cap) (hB : cap + 2 / (2:ℝ)^digits ≤ B)
    (exactY : ∀ v ∈ places, ∀ i σ, good v i σ →
      RegisterModel H I n rows N ℓ A digits ρ B cap 0 (Y v i σ))
    (hv : let coord := stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead
          (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
            σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)) =
              traceVector Zpre) :
    U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre := by
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  let ok := fun z : T => good z.1.val z.2.1 z.2.2
  let Y₀ := fun z : T => Y z.1.val z.2.1 z.2.2
  have hc : 0 ≤ cap := zero_le_one.trans hcap
  have hb : 2 / (2:ℝ)^digits ≤ B := (le_add_of_nonneg_left hc).trans hB
  obtain ⟨blocks,change,right,left,hblocks,hrank,hchange,hright,hleft,readout⟩ :=
    Q484.ExtensionsFull.extract_all (Core:=H) (Rep:=I) (copies:=A) (width:=ρ)
      (digits:=digits) ok Y₀ hb hc
      (fun z => exactY z.1.val z.1.property z.2.1 z.2.2)
  unfold U29TraceBlocks
  intro _ _ _ coord
  refine ⟨blocks,change,right,left,?_⟩
  intro read
  refine ⟨hblocks,hrank,hchange,hright,hleft,readout,?_⟩
  let term := fun v : Ideal (𝓞 F) =>
    ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
      σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)
  refine Eq.trans ?_ ((places.sum_attach term).trans hv)
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold term
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ hσ => ?_
  have e : read (v,i,σ) = fun ab => Y v.val i σ ab.1 ab.2 :=
    funext fun j => readout (v,i,σ) j (Finset.mem_filter.mp hσ).2
  rw [e]

end

theorem u29_actual_trace_blocks {seq degree : ℕ → ℕ} (paper : PaperScale seq degree)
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
      Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) ∧
      U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre := by
  obtain ⟨C₀,jointTrace⟩ := u29_actual_trace_witness paper hk₀ ex b C growth cardF cardL
  refine ⟨C₀,?_⟩
  filter_upwards [jointTrace] with j joint
  intro stage t u q digits B P R F L I H fF nf fL fI dI fH dH n rows N ℓ A ρ hdim
  intro cap hcap hsize hu hstage fw places hs K fK embed hdense ultra prime hprime compat
  intro original samples hp hr hC hq coeff hfit p fp hn0 hover hnorm hint hunit w hp0 hw
  intro origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge
  intro reps hdis hwgt α β baseDen s paths len factors m d a h ha hh hneD hd hk hlen hf hx
  intro hsample hfield hprec hden harch hemb htensor hgrid packed D hD hpCard hdCard hlCard model
  intro good coord width ref
  obtain ⟨Y,lift,G,Zpre,stable,conjugate,exactY,approxY,hG,liftBound,hv,herr,
      capOne,capB,capDigits,multBound,multDigits,card⟩ :=
    joint (F:=F) (L:=L) (I:=I) (H:=H) n rows N ℓ A ρ hdim cap hcap hsize hu hstage
      fw places hs K embed hdense ultra prime hprime compat original samples hp hr hC hq
      coeff hfit p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀
      budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      m d a h ha hh hneD hd hk hlen hf hx hsample hfield hprec hden harch hemb htensor
      hgrid packed D hD hpCard hdCard hlCard model
  refine ⟨Y,lift,G,Zpre,stable,conjugate,exactY,approxY,hG,liftBound,hv,herr,
    capOne,capB,capDigits,multBound,multDigits,card,?_⟩
  exact u29_trace_blocks_of_exact H I A digits ρ t B cap places good Y lift Zpre
    capOne capB exactY hv

#print axioms u29_trace_blocks_of_exact
#print axioms u29_actual_trace_blocks
end Q484.Unnumbered20
