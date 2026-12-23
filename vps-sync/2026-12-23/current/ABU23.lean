import ABU23Trace
import ABU23Registers
import U23LiftScale
import U23TripleCard
import Q484.ExtensionsFull.Frob
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open IsDedekindDomain

theorem abu23 {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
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
    False := by
  obtain ⟨C₀,hscale⟩ := u23_lift_scale paper hk a b C growth
  refine ⟨C₀,?_⟩
  filter_upwards [hscale, u23_registers paper hk ha C₀] with i scale regs
  intro P R stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu
  intro targets data plane complete extend cat terminal X fX y physical active core hwidth hn hN hgrid
  intro budget hC hbudget fw imag himag places ne A₁ A₂ hc₁ hc₂ hc₃ hc₄ U V reference sample₀ sample
  intro hsmax K normK embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
  intro p primeP hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
  intro σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt α β baseDen s paths len factors
  intro depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
  intro hemb htensor hsize packed δ hD gap hgap hsmall model
  have hn' : 0 < N / 2^ℓ := Nat.div_pos hN (by positivity)
  letI : Nonempty (sliceData n m N ℓ) := ⟨(⟨0,hn⟩, fun _ => ⟨0,hn'⟩)⟩
  letI : Nonempty V := ⟨fun _ => ⟨0,Fintype.card_pos⟩⟩
  obtain ⟨hb,hw₁,hw₂,_⟩ := scale
  obtain ⟨hB,hb'⟩ := hb budget hbudget
  let good := fun v j (σ : F →ₐ[ℚ] ℂ) => σ ∈ reps v j ∪ (reps v j).image conjEmbedding
  have hconj : ∀ v ∈ places, ∀ j σ, good v j σ → good v j (conjEmbedding σ) := by
    intro v _ j σ hσ
    rcases Finset.mem_union.mp hσ with h₁|h₂
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h₁))
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp h₂
    rw [conjEmbedding_twice]
    exact Finset.mem_union.mpr (.inl hτ)
  let Triple := Ideal (𝓞 F) × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨Z,hZ⟩ := select_exact (fun z : Triple => z.1 ∈ places ∧ good z.1 z.2.1 z.2.2)
    (fun z => (sample₀ z.1 z.2.1).map z.2.2) _
    (fun z hz => model z.1 hz.1 z.2.1 z.2.2 hz.2)
  let Y := fun v i => orient imag (fun σ => Z (v,i,σ))
  have hY (v) (hv : v ∈ places) (i σ) (hσ : good v i σ) :
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i σ) ∧
      ∀ a b, ‖σ (sample₀ v i a b) - Y v i σ a b‖ ≤ gap := by
    unfold Y
    rcases orient_cases imag (fun τ => Z (v,i,τ)) σ with eq | eq
    · rw [eq]
      exact hZ (v,i,σ) ⟨hv,hσ⟩
    · rw [eq]
      obtain ⟨h₁,h₂⟩ := hZ (v,i,conjEmbedding σ) ⟨hv,hconj v hv i σ hσ⟩
      refine ⟨registerModel_conj h₁,fun a b => ?_⟩
      have hh := h₂ a b
      change ‖star (σ (sample₀ v i a b)) - Z (v,i,conjEmbedding σ) a b‖ ≤ _ at hh
      change ‖σ (sample₀ v i a b) - star (Z (v,i,conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact hh
  let read := stationRead (H:=n) (m:=m) (N:=N) (s:=ℓ) (sliceRead n m N ℓ)
  let raw := fun (v : Ideal (𝓞 F)) (j : L) (σ : F →ₐ[ℚ] ℂ) => sliceVector ((sample₀ v j).map σ)
  have hfrob : ∀ v ∈ places, ∀ j σ, ‖raw v j σ‖ =
      ‖(WithLp.toLp 2 (fun x : U × V => read x.1 x.2 (raw v j σ)) :
        EuclideanSpace ℂ (U × V))‖ := by
    intro v _ j σ
    apply congrArg norm
    ext x
    exact (stationRead_sliceRead x.1 x.2 (raw v j σ)).symm
  have hy := fun (v : Ideal (𝓞 F)) (j : L) => orient_conj imag himag (fun σ => Z (v,j,σ))
  obtain ⟨lift,G,Zpre,hG,hl,hv,herr⟩ :=
    abu23_trace fw q t places hsmax K embed hdense ultra prime hprime compat
      original sample P R b C hp hr hC₁ hq coeff hfit p hn0 hover hnorm hint hunit w hp0 hw
      origDen hne0 clear0 H₀ height0 hH₀ fitting σ₀ hne target reference href hentry
      X₀ hx₀ Z₀ hz₀ u approx charge reps hdis hwgt baseDen s paths len factors depth denCost pathCost h ha₁ hh
      hneD hd hcount hlen hf hx hsample hfield hprec hden harch read stationRead_sliceRead_norm raw
      (by intro v j σ r c; unfold read; rw [stationRead_sliceRead] <;> rfl) hfrob hemb htensor hsize packed δ hD
      (fun v j σ => sliceVector (Y v j σ))
      (fun v hv j σ hσ => (sliceVector_error ((sample₀ v j).map σ) (Y v j σ) hgap (hY v hv j σ hσ).2).trans hsmall)
      (by
        intro v hv j σ hσ r c
        unfold read stationRead
        rw [sliceRead_apply,sliceRead_apply]
        exact hy v j σ _ _)
      (by change 2 ≤ (stage : ℝ); linarith)
  have hc := u23_triple_card F L places stage A₁ A₂ hc₁ hc₂ hc₃ hc₄
  refine regs (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete
    extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid budget hC hB hb'
    good places Y hconj hy (fun v hv j σ hσ => (hY v hv j σ hσ).1)
    P R (b+2) C hw₁ hw₂ hc lift G Zpre hG ?_ ?_ herr
  · intro v hv' j σ hσ
    apply hl v hv' j σ
    -- Eliminate both filters before comparing predicates with different decisions.
    simp only [Finset.mem_filter, good] at hσ ⊢
    exact hσ
  refine Eq.trans ?_ hv
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr ?_ (fun σ _ => ?_)
  · ext σ
    simp only [Finset.mem_filter,good]
  · have heq (r : U) (c : V) :
        stationRead (H:=n) (m:=m) (N:=N) (s:=ℓ) entryRead r c
          (fun ab => Y v j σ ab.1 ab.2) = read r c (sliceVector (Y v j σ)) := by
      unfold read stationRead
      rw [sliceRead_apply] <;> rfl
    simp only [sampleTensorFrob,heq] <;> rfl

#print axioms abu23
end Q484.Unnumbered20
