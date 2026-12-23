import U23FixedSitesDenominator
import N10UniformReadBudget
import Q484.ExtensionsFull.Conj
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


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open IsDedekindDomain

open Polynomial
open scoped Matrix.Norms.Operator

private theorem representativeReadNorm {F : Type} [Field F] [NumberField F]
    {n m N ℓ : ℕ} (X : SliceArray n m N ℓ F)
    (Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (hy : ∀ σ r c, Y (conjEmbedding σ) r c = star (Y σ r c))
    (σ : F →ₐ[ℚ] ℂ) :
    ‖sliceVector (X.map σ) - sliceVector (Y σ)‖ =
      ‖sliceVector (X.map (conjEmbedding σ)) - sliceVector (Y (conjEmbedding σ))‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro z _
  let w := sliceCoords n m N ℓ z
  change ‖σ (X (w.1,w.2.1) w.2.2) - Y σ (w.1,w.2.1) w.2.2‖ ^ 2 =
    ‖conjEmbedding σ (X (w.1,w.2.1) w.2.2) -
      Y (conjEmbedding σ) (w.1,w.2.1) w.2.2‖ ^ 2
  rw [conjEmbedding_apply,hy,← star_sub,norm_star]

theorem n10RepresentativeReadPacket {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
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
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (P * R ^ (b + 2) / 2)),
    ∃ den : ↥places → L → Ideal (𝓞 F),
      (∀ v j, den v j = maximalDen (fun z : U × V => sample v.val j z.1 z.2)) ∧
      (∀ v j, den v j ≠ ⊥) ∧
      (∀ v j r c, IdealClears (den v j) (sample v.val j r c)) ∧
      (∀ v j, normalizedLogNorm (den v j) / Real.log 2 ≤
        (depth : ℝ) * s.card * denCost) ∧
      (∀ v j (σ : F →ₐ[ℚ] ℂ) r c, normalizedLogNorm (den v j) / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample v.val j r c)‖) ≤
          (depth : ℝ) * s.card * denCost + (pathCost + (depth : ℝ) * h)) ∧
      (∀ (v : ↥places) (j : L) (σ : F →ₐ[ℚ] ℂ),
        let price := Real.logb 2 (Module.finrank ℚ F : ℝ) +
          Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
          (q : ℝ) + (t : ℝ) * (normalizedLogNorm (den v j) / Real.log 2) +
          (t : ℝ) * Real.logb 2 (2 + ‖sliceVector ((sample₀ v.val j).map σ)‖) +
          Real.logb 2 (2 + (Module.finrank ℚ F : ℝ)^2 * (Fintype.card L : ℝ))
        price ≤ P * R ^ (b + 1) ∧ price ≤ P * R ^ (max 1 (b + 2) - 1)) ∧
    ∀ (δ : ℝ) (hD : b + 2 + C + 3 < δ)
    (gap : ℝ) (hgap : 0 ≤ gap)
    (hsmall : Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * gap ≤ (2 : ℝ)^(-(P*R^δ)))
    (model : ∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ), σ ∈ reps v j →
      RegisterModel H I n m N ℓ A digits ρ B budget gap ((sample₀ v j).map σ)),
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let coord := stationRead (H:=n) (m:=m) (N:=N) (s:=ℓ) entryRead
    let width := Fintype.card (sliceData n m N ℓ)
    let ref := identityPower (m*ℓ) width t ∘ streamEntries (m*ℓ) width t
    ∃ (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
      (lift : Ideal (𝓞 F) → L → F) (G Zpre : StationStreams (m*ℓ) width t → ℝ),
      (∀ v ∈ places, ∀ i σ, good v i σ →
        let err := fun τ : F →ₐ[ℚ] ℂ => sliceVector ((sample₀ v i).map τ) - sliceVector (Y v i τ)
        ‖err σ‖ = ‖err (conjEmbedding σ)‖ ∧ ‖err σ‖ ≤ (2:ℝ)^(-(P*R^δ)) ∧
          ‖err (conjEmbedding σ)‖ ≤ (2:ℝ)^(-(P*R^δ))) ∧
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
      let W := (2:ℝ)^(P*R^(b+2+C+2))
      let rows := m
      let j := i
      let U := stage
      let k := seq i ^ C₀
      let b := digits
      let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
      let T := ↥places × L × (F →ₐ[ℚ] ℂ)
      let State := Fin A × (I × H)
      let d := Fintype.card (sliceData n rows N ℓ)
      let Endpt := EndIndex (rows*ℓ) d
      let weight := u29TraceWeight places good lift
      let c := fun z : T => (z.1,z.2.1,conjEmbedding z.2.2)
      ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
        (change : T → ℕ → Fin 2 → Matrix State State ℂ)
        (right : T → Matrix State Endpt ℂ)
        (left : T → Matrix Endpt State ℂ)
        (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
        (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ),
        let M := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
          let b := chainLetter w i
          assignedBlocks (repeatedInput I (blocks z i b)) + P z i b * Q z i b
        (∀ z i b, P z i b * Q z i b = change z i b) ∧
        (∀ z i b a j col, EntryRange k ((2:ℝ)^k + 2) (blocks z i b a j col)) ∧
        (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (P z i b j col)) ∧
        (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (Q z i b j col)) ∧
        (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (right z i j)) ∧
        (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (left z i j)) ∧
        (∀ z, EntryRange k ((2:ℝ)^k + 2) (weight z)) ∧
        (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
        (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
        (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
          (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
            (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
              Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
        (∀ z i b a, blocks (c z) i b a = (blocks z i b a).map (starRingEnd ℂ)) ∧
        (∀ z i b, P (c z) i b = (P z i b).map (starRingEnd ℂ)) ∧
        (∀ z i b, Q (c z) i b = (Q z i b).map (starRingEnd ℂ)) ∧
        (∀ z, left (c z) = (left z).map (starRingEnd ℂ)) ∧
        (∀ z, right (c z) = (right z).map (starRingEnd ℂ)) ∧
        (∀ z, weight (c z) = star (weight z)) ∧
        (∀ x : ChainEntries (rows*ℓ) d t,
          (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
            traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x)) ∧
        ∃ enc : ℂ → GaussianInt[X],
          enc 0 = 0 ∧
          (∀ z n, (enc (star z)).coeff n = star ((enc z).coeff n)) ∧
          (∀ (x : ℝ) n, ((enc (x : ℂ)).coeff n).im = 0) ∧
          (∀ z : ℂ, ‖z‖ ≤ 2^k →
            (enc z).natDegree ≤ b+k+1 ∧
            gaussianMass (enc z) ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
            (∀ n, |((enc z).coeff n).re| ≤ 1 ∧ |((enc z).coeff n).im| ≤ 1) ∧
            ‖z - gaussianEval gaussianPlus b 2 (enc z)‖ ≤ 1/2^b) ∧
          (∀ z, weight z = 0 → enc (weight z) = 0) ∧
          let s := rows*ℓ
          let m := 2*k+5*U+6
          let r := (s+2)*m+5*U+2
          let prec : ℝ := ((b/4 : ℕ) : ℝ)
          let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => enc x * Polynomial.X^b)
          let P' := fun z (i : Fin s) j => (P z i.val j).map enc
          let Q' := fun z (i : Fin s) j => (Q z i.val j).map enc
          let L' := fun z => (left z).map enc
          let R' := fun z => (right z).map enc
          let wt := fun z => enc (weight z)
          let p := fun e : ChainEntries s d t =>
            ∑ z, assignedChain (c' z) (P' z) (Q' z) (wt z) (L' z) (R' z) e
          let shift := t*(b+s*(b+b)+b)+b
          let e := streamEntries s d t
          let ref := identityPower s d t ∘ e
          let supp := fun x => gaussianSupport shift (p x)
          let coeffs := fun x => gaussianRealCoeff shift (p x)
          let mass := fun x => (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2
          let full := fun x => ∑ i ∈ supp (e x), (coeffs (e x) i : ℝ) * (2:ℝ)^i
          let δ := (2:ℝ)^(-((U:ℝ)^380))
          let sharp := (2:ℝ)^(-(b:ℝ) + (seq j:ℝ)^(C₀+4))
          let η := (2:ℝ)^(-prec+t+k+((t:ℝ)+r*t)) +
            (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t
          let cutoff := seq j
          let tail := Real.sqrt ((∑ x, mass (e x)) / ((2:ℝ)^(cutoff+1))^2)
          let Zfinal := fun x => dyadicTrunc (supp (e x)) (coeffs (e x)) cutoff
          (s ≤ U ∧ 0 < d ∧ d ≤ 2^U ∧ Fintype.card State + ρ ≤ 2^(2*U)) ∧
          (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
          (∀ x n, ((p x).coeff n).im = 0 ∧
            ∀ a : ℕ, gaussianRealCoeff a (p x) ((n:ℤ)-a) = ((p x).coeff n).re) ∧
          (shift ≤ 2^(2*U) ∧
          (∀ x, (p x).natDegree ≤ 2*shift) ∧
          (∀ x, ∀ i ∈ supp x, -(shift:ℤ) ≤ i ∧ i ≤ shift) ∧
          ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ ∧
          frob (Zpre - u29Full shift (p ∘ e)) ≤ sharp ∧
          frob (Zpre - u29Full shift (p ∘ e)) ≤ η ∧
          ‖realToArray Zpre - realToArray full‖ ≤ sharp ∧
          ‖realToArray Zpre - realToArray full‖ ≤ η ∧
          Real.sqrt ((∑ x, mass x) / ((2:ℝ)^(cutoff+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
          tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
          δ + η + tail ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
          frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
          ∀ x, ∃ z : ℤ, Zfinal x = (z:ℝ) / 2^cutoff) ∧
          let M := fun v => u29M (c' v) (P' v) (Q' v)
          let L := fun v => (L' v).submatrix id (u29Swap I H A)
          let R := fun v => (R' v).submatrix (u29Swap I H A) id
          ∃ w : Fin (2*shift+1) → ℂ, (∀ i, laurentNodes shift i ≠ 0) ∧
            grouped s d t (Zfinal ∘ e.symm) =
              ∑ a : (Fin (2*shift+1) × Bool) × T,
                let z := laurentNodes shift a.1.1
                let f := if a.1.2 then gaussianPlus else gaussianMinus
                (w a.1.1 / 2) • (gaussianEval f b z (wt a.2) •
                  chainOutput (t := t) (fun bits i => (M a.2 bits i).map (gaussianEval f (2*b) z))
                    ((R a.2).map (gaussianEval f b z)) ((L a.2).map (gaussianEval f b z))) := by
  obtain ⟨C₀,stages⟩ := u23_fixed_sites_denominator paper hk ha b C growth
  refine ⟨C₀,?_⟩
  filter_upwards [stages] with i joint
  intro P R stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu
  intro targets data plane complete extend cat terminal X fX y physical active core hwidth hn hN hgrid
  intro budget hC hbudget fw imag himag places ne A₁ A₂ hc₁ hc₂ hc₃ hc₄ U V reference sample₀ sample
  intro hsmax K normK embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
  intro p primeP hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
  intro σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt α β baseDen s paths len factors
  intro depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
  intro hemb htensor hsize packed
  obtain ⟨den,eqDen,nonzero,clears,denBound,heightBound,packet⟩ :=
    joint (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu
      targets data plane complete extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid
      budget hC hbudget fw imag himag places A₁ A₂ hc₁ hc₂ hc₃ hc₄ sample₀
      hsmax K embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
      p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
      σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
      hemb htensor hsize packed
  have readBudget := n10UniformReadBudget places sample₀ baseDen s paths len factors
    depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample
    stage A₁ A₂ q P R b hp hr (by linarith only [hu]) hc₄ hc₂ hc₃ hfield hprec hden hsize
  refine ⟨den,eqDen,nonzero,clears,denBound,heightBound,?_,?_⟩
  · intro v j σ
    rw [eqDen v j]
    exact ((readBudget.2.2.2 v.val v.property j).2.2.2 σ).2.2
  · intro δ hD gap hgap hsmall model good coord width ref
    have paired : ∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ), good v j σ →
        RegisterModel H I n m N ℓ A digits ρ B budget gap ((sample₀ v j).map σ) := by
      intro v hv j σ hσ
      rcases Finset.mem_union.mp hσ with hrep | himage
      · exact model v hv j σ hrep
      obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp himage
      exact registerModel_conj (model v hv j τ hτ)
    refine Exists.elim (packet δ hD gap hgap hsmall paired) (fun Y ys =>
      Exists.elim ys (fun lift ls => Exists.elim ls (fun G gs =>
        Exists.elim gs (fun Zpre result => ?_))))
    refine ⟨Y,lift,G,Zpre,?_,result⟩
    intro v hv i σ hσ err
    have eq : ‖err σ‖ = ‖err (conjEmbedding σ)‖ :=
      representativeReadNorm (sample₀ v i) (Y v i) (result.2.1 v i) σ
    have small : ‖err σ‖ ≤ (2:ℝ)^(-(P*R^δ)) := result.2.2.2.1 v hv i σ hσ
    exact ⟨eq,small,eq.ge.trans small⟩

#print axioms n10RepresentativeReadPacket
end Q484.Unnumbered20
