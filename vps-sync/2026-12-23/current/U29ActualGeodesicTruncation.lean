import U29PhysicalGeodesicPrice

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField
open Q484.Main Q484.Corners Q484.Stopping Q484.Perimeter Q484.OneEquation
open scoped NumberField Classical
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option synthInstance.maxSize 8192
noncomputable section
open Filter IsDedekindDomain Polynomial
open scoped Matrix.Norms.Operator

/-- The price and all error terms are on a single truncation at the original sites. -/
def U29StationGeodesicTruncation (seq : ℕ → ℕ) (j C₀ U k : ℕ)
    {F L : Type} [Field F] [NumberField F] [Fintype L]
    (rows n N ℓ : ℕ) (places : Finset (Ideal (𝓞 F))) (cardF cardL q : ℕ)
    (Zpre G : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) (U^100) → ℝ) :
    Prop :=
    let s := rows*ℓ
    let d := Fintype.card (sliceData n rows N ℓ)
    let t := U^100
    let b : ℕ := 2^U
    let e := streamEntries s d t
    let ref := identityPower s d t ∘ e
    let γ := (Real.sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    let original := ∑ l : SharedEdge s t,
      (Real.log (Fintype.card (edgeAlphabet d l)) / Real.log 2) *
        Q484.Tensor.δ (chainPosition s U '' edgeSupport l)
    let M := original - t * γ / 2 + 3 * ((103:ℝ)+cardF+cardL+cardF) * U
    let shift := t*(b+s*(b+b)+b)+b
    let r := (s+2)*(2*k+5*U+6)+5*U+2
    let δ := (2:ℝ)^(-((U:ℝ)^380))
    let sharp := (2:ℝ)^(-(b:ℝ) + (seq j:ℝ)^(C₀+4))
    let η := (2:ℝ)^(-((b/4 : ℕ):ℝ)+t+k+((t:ℝ)+r*t)) +
      (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)):ℝ)*(1/2^b)*((2:ℝ)^r)^t
    ∃ (supp : ChainEntries s d t → Finset ℤ) (coeffs : ChainEntries s d t → ℤ → ℤ)
      (Zfinal : StationStreams s d t → ℝ),
      let full := fun x => ∑ i ∈ supp (e x), (coeffs (e x) i : ℝ) * (2:ℝ)^i
      let tail := Real.sqrt ((∑ x, (∑ i ∈ supp (e x), |(coeffs (e x) i : ℝ)|)^2) /
        ((2:ℝ)^(seq j+1))^2)
      (∀ x, ∀ i ∈ supp x, -(shift:ℤ) ≤ i ∧ i ≤ shift) ∧
      (∀ x, Zfinal x = dyadicTrunc (supp (e x)) (coeffs (e x)) (seq j)) ∧
      (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
      (∀ x, ∃ z : ℤ, Zfinal x = (z:ℝ)/2^(seq j)) ∧
      ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ ∧
      ‖realToArray Zpre - realToArray full‖ ≤ sharp ∧
      ‖realToArray Zpre - realToArray full‖ ≤ η ∧
      frob (full - Zfinal) ≤ tail ∧
      tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
      δ + η + tail ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
      frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
      0 ≤ M ∧ geodesicLogBound (chainPosition s U) (siteBasis s d t)
        (grouped s d t (Zfinal ∘ e.symm)) M

private theorem extendPhysicalPrice29
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 data result : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧ data)
    (price : data → result) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧ data ∧ result := by
  obtain ⟨a,b,c,d,e,f,g,h₀,i,j,k,l,m,n,o,p,packed⟩ := h
  exact ⟨a,b,c,d,e,f,g,h₀,i,j,k,l,m,n,o,p,packed,price packed⟩

/-- The uniform growth exponent precedes all stage-dependent field, sample,
and physical data. The original trace, lift and divisible array are retained. -/
theorem u29_actual_geodesic_truncation (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    {seq degree : ℕ → ℕ} (paper : PaperScale seq degree)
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
      (n rows N ℓ A ρ : ℕ)
    {Aux : Type} [Fintype Aux] (y : ℝ)
    (physical : PhysicalWordSizes (Fintype.card I) Aux H rows N ℓ stage y)
    (active : A = uniformActive (N^rows) (Fintype.card I) (stage*((waveIndices y).card+1)))
    (core : n = Fintype.card H)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N)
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
      U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre ∧
      (∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding)) ∧
      U29PhysicalTruncationData (F:=F) (L:=L) (I:=I) (H:=H) (rows:=rows) (n:=n) (N:=N) (ℓ:=ℓ) seq j C₀ stage (seq j ^ C₀) digits t
        A ρ places reps Y lift Zpre ((2:ℝ)^(P*R^(b+2+C+2))) q G ∧
      U29StationGeodesicTruncation (F:=F) (L:=L) seq j C₀ stage (seq j ^ C₀)
        rows n N ℓ places cardF cardL q Zpre G := by
  obtain ⟨C₀,stages⟩ := u29_actual_physical_truncation paper hk₀ ex b C growth cardF cardL
  refine ⟨C₀,?_⟩
  filter_upwards [stages] with j joint
  intro stage t u q digits B P R F L I H fF nf fL fI dI fH dH n rows N ℓ A ρ Aux fAux y physical active core hwidth hn hN
  intro cap hcap hsize hu hstage fw places hs K fK embed hdense ultra prime hprime compat
  intro original samples hp hr hC hq coeff hfit p fp hn0 hover hnorm hint hunit w hp0 hw
  intro origDen hne0 clear0 H₀ height0 hH₀ budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge
  intro reps hdis hwgt α β baseDen s paths len factors m d a h ha hh hneD hd hk hlen hf hx
  intro hsample hfield hprec hden harch hemb htensor hgrid packed D hD hpCard hdCard hlCard model
  intro good coord width ref
  refine Exists.elim (
    joint (F:=F) (L:=L) (I:=I) (H:=H) n rows N ℓ A ρ (Aux:=Aux) y physical active core hwidth hn hN
      cap hcap hsize hu hstage
      fw places hs K embed hdense ultra prime hprime compat original samples hp hr hC hq
      coeff hfit p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀
      budget σ₀ hne X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      m d a h ha hh hneD hd hk hlen hf hx hsample hfield hprec hden harch hemb htensor
      hgrid packed D hD hpCard hdCard hlCard model) (fun Y ys =>
    Exists.elim ys (fun lift ls => Exists.elim ls (fun G gs =>
      Exists.elim gs (fun Zpre traceFacts => ?_))))
  refine ⟨Y,lift,G,Zpre,extendPhysicalPrice29 traceFacts ?_⟩
  intro data
  exact u29_physical_geodesic_price extension comparison boundary seq j C₀ stage (seq j ^ C₀)
    (F:=F) (L:=L) (I:=I) (H:=H) A ρ (rows:=rows) (n:=n) (N:=N) (ℓ:=ℓ) (Aux:=Aux)
    y physical active core hwidth places cardF cardL hpCard hdCard hlCard reps Y lift
    ((2:ℝ)^(P*R^(b+2+C+2))) q Zpre G data

#print axioms U29StationGeodesicTruncation
#print axioms u29_actual_geodesic_truncation
end
end Q484.Unnumbered20
