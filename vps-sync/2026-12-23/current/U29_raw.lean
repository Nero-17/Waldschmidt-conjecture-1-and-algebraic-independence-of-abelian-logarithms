import U23OriginalStationPacket
import Q484.Criterion.StreamApprox
import Q484Recovery059
import Q484.Spectral.SampleTraceRound
import Q484.Quant.DiscWidth
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096


open Q484.Perimeter Q484.OneEquation

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open IsDedekindDomain

open Polynomial
open scoped Matrix.Norms.Operator

/-- Relabel both the integer witness and the entire error with the same equivalence. -/
theorem u29_raw_stream {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T)
    (Y : T → ℝ) (G Z : S → ℝ) (q : ℕ) (δ : ℝ)
    (hg : ∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ) ∧
      (2:ℝ)^q * G x = ((2^q * (2^q*z) : ℤ) : ℝ))
    (ht : frob ((Y ∘ e) - G - Z) ≤ δ) :
    (∀ x : S, ∃ z : ℤ, G x = 2^q * (z:ℝ) ∧
      (G ∘ e.symm) (e x) = 2^q * (z:ℝ) ∧
      (2:ℝ)^q * (G ∘ e.symm) (e x) = ((2^q * (2^q*z) : ℤ) : ℝ)) ∧
    ‖realToArray (Y ∘ e) - realToArray G - realToArray Z‖ ≤ δ ∧
    frob (Y - (G ∘ e.symm) - (Z ∘ e.symm)) ≤ δ := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨z,hz,hz'⟩ := hg x
    exact ⟨z,hz,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hz,
      by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hz'⟩
  · rw [← realToArray_sub,← realToArray_sub,realToArray_norm]
    exact ht
  · rw [← frob_relabel e (Y - (G ∘ e.symm) - (Z ∘ e.symm))]
    have eq : (Y - (G ∘ e.symm) - (Z ∘ e.symm)) ∘ e = (Y ∘ e) - G - Z := by
      funext x
      simp only [Function.comp_apply,Pi.sub_apply,Equiv.symm_apply_apply]
    rw [eq]
    exact ht

theorem u29_raw {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (b C : ℝ) (growth : ℕ) :
    ∃ C₀ : ℕ, ∀ᶠ i in atTop,
    let P := precision a (seq i) (D i)
    let R := smoothR (seq i)
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C₀)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    {X : Type} [Fintype X] (y : ℝ)
    (physical : PhysicalWordSizes (Fintype.card I) X H m N ℓ stage y)
    (active : A = uniformActive (N^m) (Fintype.card I) (stage*((waveIndices y).card+1)))
    (core : n = Fintype.card H)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget)
    (hbudget : budget ≤ (2 : ℝ)^(seq i ^ growth))
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag^2 = -1)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (A₁ A₂ : ℕ) (hc₁ : places.card ≤ Module.finrank ℚ F)
    (hc₂ : Module.finrank ℚ F ≤ 2^(A₁ * stage))
    (hc₃ : Fintype.card L ≤ 2^(A₂ * stage)) (hc₄ : A₁ + A₂ + A₁ ≤ stage),
    let U := Row m ℓ
    let V := Col n m N ℓ
    let reference := identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t
    ∀ (sample₀ : Ideal (𝓞 F) → L → SliceArray n m N ℓ F),
    let sample : Ideal (𝓞 F) → L → Matrix U V F :=
      fun v j => Matrix.of fun x y => readMatrix (sample₀ v j) (x,y)
    ∀ (hsmax : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix U V F)
    (hp : 0 < P) (hr : 8 ≤ R) (hC₁ : 0 ≤ C)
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
    (fitting : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (target : Matrix U V ℝ)
    (href : ∀ j, reference j = ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r s, ‖(target r s : ℂ)‖ ≤ 1)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ (U × V)) (hz₀ : ∀ i j, Z₀ (i,j) = (target i j : ℂ))
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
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
    (depth : ℕ) (denCost pathCost h : ℝ) (ha₁ : 0 ≤ pathCost) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ denCost * Real.log 2)
    (hcount : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ pathCost)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, len j ≤ depth)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, sample v.val i r c =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (hfield : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ P * R ^ b)
    (hprec : (q : ℝ) ≤ P * R ^ b)
    (hden : (t : ℝ) * ((depth : ℝ) * s.card * denCost) ≤ P * R ^ b)
    (harch : (t : ℝ) * (pathCost + (depth : ℝ) * h) ≤ P * R ^ b)
    (hemb : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) ≤ P * R ^ b)
    (htensor : Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) ≤ P * R ^ b)
    (hsize : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) *
      (2 : ℝ)^((depth : ℝ) * s.card * denCost + (pathCost + (depth : ℝ) * h))) ≤ P * R ^ b)
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ (b + 2) / 2))
    (δ : ℝ) (hD : b + 2 + C + 3 < δ)
    (gap : ℝ) (hgap : 0 ≤ gap)
    (hsmall : Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * gap ≤ (2 : ℝ)^(-(P*R^δ)))
    (model : ∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ), σ ∈ reps v j ∪ (reps v j).image conjEmbedding →
      RegisterModel H I n m N ℓ A digits ρ B budget gap ((sample₀ v j).map σ)),
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let coord := stationRead (H:=n) (m:=m) (N:=N) (s:=ℓ) entryRead
    let width := Fintype.card (sliceData n m N ℓ)
    let ref := identityPower (m*ℓ) width t ∘ streamEntries (m*ℓ) width t
    ∃ (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
      (lift : Ideal (𝓞 F) → L → F) (G Zpre : StationStreams (m*ℓ) width t → ℝ),
      ((t:ℝ) = u^100 ∧ q = ⌈(seq i:ℝ) * (D i:ℝ) ^ (a/2)⌉₊ ∧
       Function.Injective (chainPosition (m*ℓ) u) ∧
       TreeSpan (chainPosition (m*ℓ) u) Set.univ
         (1 + 2 * ((sqrt (1 + 4 * ((u^20)⁻¹)^2) - 1) / 2))) ∧
      (let e := streamEntries (m*ℓ) width t
       (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ) ∧
         (G ∘ e.symm) (e x) = 2^q * (z:ℝ) ∧
         (2:ℝ)^q * (G ∘ e.symm) (e x) = ((2^q * (2^q*z) : ℤ) : ℝ)) ∧
       ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ (2:ℝ)^(-(u^380)) ∧
       frob (identityPower (m*ℓ) width t - (G ∘ e.symm) - (Zpre ∘ e.symm)) ≤ (2:ℝ)^(-(u^380))) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ)) ∧
      (∀ v i σ r c, Y v i (conjEmbedding σ) r c = star (Y v i σ r c)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i σ)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        ‖sliceVector ((sample₀ v i).map σ) - sliceVector (Y v i σ)‖ ≤ (2:ℝ)^(-(P*R^δ))) ∧
      (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
      ((∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ) ∧
          (2:ℝ)^q * G x = ((2^q * (2^q*z) : ℤ) : ℝ)) ∧
        (∀ y, ∃ z : ℤ, (G ∘ (streamEntries (m*ℓ) width t).symm) y = 2^q * (z:ℝ) ∧
          (2:ℝ)^q * (G ∘ (streamEntries (m*ℓ) width t).symm) y =
            ((2^q * (2^q*z) : ℤ) : ℝ))) ∧
      (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2:ℝ)^(P*R^(b+2+C+2))) ∧
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)) = traceVector Zpre ∧
      frob (ref - G - Zpre) ≤ (2:ℝ)^(-(u^380)) ∧
      1 ≤ budget ∧ budget + 2 / (2:ℝ)^digits ≤ B ∧ budget ≤ 2^digits ∧
      (2:ℝ)^(P*R^(b+2+C+2)) + 2 / (2:ℝ)^digits ≤ B ∧
      (2:ℝ)^(P*R^(b+2+C+2)) ≤ 2^digits ∧
      Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) ∧
      (let rows := m
       let cap := budget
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
           σ (lift v.val i) • sampleTensorFrob coord t (read (v,i,σ))) = traceVector Zpre) ∧
      (∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding)) ∧
      U29PhysicalTruncationData (I:=I) (H:=H) (rows:=m) (n:=n) (N:=N) (ℓ:=ℓ)
        seq i C₀ stage (seq i ^ C₀) digits t A ρ places reps Y lift Zpre
        ((2:ℝ)^(P*R^(b+2+C+2))) q G := by
  obtain ⟨C₀,stages⟩ := u23_original_station_packet paper hk ha b C growth
  refine ⟨C₀,?_⟩
  filter_upwards [stages] with i joint
  intro P R stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu
  intro targets data plane complete extend cat terminal X fX y physical active core hwidth hn hN hgrid
  intro budget hC hbudget fw imag himag places ne A₁ A₂ hc₁ hc₂ hc₃ hc₄ U V reference sample₀ sample
  intro hsmax K normK embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
  intro p primeP hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
  intro σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt α β baseDen s paths len factors
  intro depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
  intro hemb htensor hsize packed δ hD gap hgap hsmall model
  intro good coord width ref
  refine Exists.elim (
    joint (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu
      targets data plane complete extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid
      budget hC hbudget fw imag himag places A₁ A₂ hc₁ hc₂ hc₃ hc₄ sample₀
      hsmax K embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
      p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
      σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
      hemb htensor hsize packed δ hD gap hgap hsmall model) (fun Y ys =>
    Exists.elim ys (fun lift ls => Exists.elim ls (fun G gs =>
      Exists.elim gs (fun Zpre packet => ?_))))
  have size : (m*ℓ:ℕ) ≤ stage := (disc_width hn hN hgrid).1
  have hsU : ((m*ℓ:ℕ):ℝ) ≤ u := by unfold u; exact_mod_cast size
  have ht : (t:ℝ) = u^100 := by unfold t u; rw [Nat.cast_pow]
  exact ⟨Y,lift,G,Zpre,⟨ht,rfl,(actualStationWitness29 hs hu hsU).1,
    (stationActual059 hs hu hsU).2.2.2⟩,
    u29_raw_stream (streamEntries (m*ℓ) width t) (identityPower (m*ℓ) width t) G Zpre q
      ((2:ℝ)^(-(u^380))) packet.2.2.2.2.2.1.1 packet.2.2.2.2.2.2.2.2.1,
    packet⟩

#print axioms u29_raw_stream
#print axioms u29_raw
end Q484.Unnumbered20
