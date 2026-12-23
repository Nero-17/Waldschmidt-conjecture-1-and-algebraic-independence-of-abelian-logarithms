import ABU23
import U23OriginalImageExclusion
import Q484.TraceFull.OnePlace
import Q484.TraceFull.AsymCharge
import Q484.TraceFull.AsymExtras
import Q484.Criterion.StreamReal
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


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open IsDedekindDomain

open Polynomial
open scoped Matrix.Norms.Operator

/-- The original and sampled tensor powers share a clearing ideal. The same
original matrix supplies the local multiplier bounds and the station packet. -/
theorem n4Trace {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (b C : ℝ) (growth degree : ℕ) (cost : ℝ) :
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
    (hdegree : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (seq i : ℝ)^degree)
    (hcost : H₀ ≤ (seq i : ℝ) * R^cost)
    (fitting : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (relative : Real.sqrt (∑ z : U × V, ‖σ₀ (original z.1 z.2) - stationIdentity z.1 z.2‖ ^ 2) ≤
      (2:ℝ)^(-(u^400)) * Real.sqrt (∑ z : U × V, ‖stationIdentity z.1 z.2‖ ^ 2))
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
    let Araw := fun j : (Fin t → U) × (Fin t → V) => ∏ k, original (j.1 k) (j.2 k)
    let Traw := fun (v : Ideal (𝓞 F)) (i : L) (j : (Fin t → U) × (Fin t → V)) => ∏ k, sample v i (j.1 k) (j.2 k)
    let common := (origDen * (∏ r ∈ s, baseDen r)^depth)^t
    common ≠ ⊥ ∧
    normalizedLogNorm common = (t:ℝ) * (normalizedLogNorm origDen +
      (depth:ℝ) * ∑ r ∈ s, normalizedLogNorm (baseDen r)) ∧
    (∀ j, IdealClears common (Araw j)) ∧
    (∀ v ∈ places, ∀ i j, IdealClears common (Traw v i j)) ∧
    (∃ (ξ : F) (c : Ideal (𝓞 F) → L → F),
      (∀ v, ‖embed v ξ‖ ≤ (2:ℝ)^(P/3)) ∧
      (∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
        localMultiple (2^q) (nodeRing F M : Set F) (ξ * Araw j)) ∧
      (∀ M ∈ places, M.IsMaximal → ∀ j,
        localMultiple (2^q) (nodeRing F M : Set F) (ξ * (Araw j - ∑ i, c M i * Traw M i j))) ∧
      ‖traceVector reference - rawVector ξ Araw‖ ≤ (2:ℝ)^(-(u^390))) ∧
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let coord := stationRead (H:=n) (m:=m) (N:=N) (s:=ℓ) entryRead
    let width := Fintype.card (sliceData n m N ℓ)
    let ref := identityPower (m*ℓ) width t ∘ streamEntries (m*ℓ) width t
    ∃ (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
      (lift : Ideal (𝓞 F) → L → F) (G Zpre : StationStreams (m*ℓ) width t → ℝ),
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
      U29PhysicalTruncationData (I:=I) (H:=H) (rows:=m) (n:=n) (N:=N) (ℓ:=ℓ)
        seq i C₀ stage (seq i ^ C₀) digits t A ρ places reps Y lift Zpre
          ((2:ℝ)^(P*R^(b+2+C+2))) q G := by
  obtain ⟨C₀,stages⟩ := u23_original_station_packet paper hk ha b C growth
  refine ⟨C₀,?_⟩
  filter_upwards [stages,asymCharge paper hk ha cost degree] with i joint bound
  intro P R stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu
  intro targets data plane complete extend cat terminal X fX y physical active core hwidth hn hN hgrid
  intro budget hC hbudget fw imag himag places ne A₁ A₂ hc₁ hc₂ hc₃ hc₄ U V reference sample₀ sample
  intro hsmax K normK embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
  intro p primeP hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hdegree hcost fitting
  intro σ₀ imaginary relative reps hdis hwgt α β baseDen s paths len factors
  intro depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
  intro hemb htensor hsize packed δ hD gap hgap hsmall model
  have hne := imaginary σ₀
  obtain ⟨bits,positive,widthBound,_⟩ := disc_width hn hN hgrid
  have hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀ := by
    let row : U := fun _ _ => 0
    let col : V := fun _ => ⟨0,positive⟩
    refine le_trans ?_ (height0 σ₀ row col)
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (le_max_left _ _))
      (Real.log_nonneg (by norm_num)))
  let target : Matrix U V ℝ := Matrix.of fun r c => (stationIdentity r c).re
  let X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V) :=
    fun σ => WithLp.toLp 2 (fun z => σ (original z.1 z.2))
  let Z₀ : EuclideanSpace ℂ (U × V) := WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
  have hx₀ (σ : F →ₐ[ℚ] ℂ) (r : U) (c : V) : X₀ σ (r,c) = σ (original r c) := rfl
  have hz₀ (r : U) (c : V) : Z₀ (r,c) = (target r c : ℂ) := by
    change stationIdentity r c = ((stationIdentity r c).re : ℂ)
    unfold stationIdentity
    split <;> simp
  have hentry (r : U) (c : V) : ‖(target r c : ℂ)‖ ≤ 1 := by
    rw [← hz₀]
    change ‖stationIdentity r c‖ ≤ 1
    unfold stationIdentity
    split <;> simp
  have href (j : (Fin t → U) × (Fin t → V)) :
      reference j = ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    refine (stream_identity_prod (s:=m*ℓ) (d:=Fintype.card (sliceData n m N ℓ)) (t:=t) j).trans ?_
    apply Finset.prod_congr rfl
    intro k _
    exact hz₀ (j.1 k) (j.2 k)
  have approx : ‖X₀ σ₀ - Z₀‖ ≤ (2:ℝ)^(-(u^400))*‖Z₀‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact relative
  have charge := bound (m*ℓ) (Fintype.card (sliceData n m N ℓ))
    (Fintype.card (F →ₐ[ℚ] ℂ)) H₀ Z₀ bits widthBound (fieldExtras hdegree) hcost
    (fun r c => by rw [hz₀]; exact hentry r c)
  intro Araw Traw common
  let shared := origDen * (∏ r ∈ s, baseDen r)^depth
  have hcommon : common ≠ ⊥ := by
    have hd' : (∏ r ∈ s, baseDen r) ≠ 0 := Finset.prod_ne_zero_iff.mpr hneD
    change (origDen * (∏ r ∈ s, baseDen r)^depth)^t ≠ 0
    exact pow_ne_zero t (mul_ne_zero (show origDen ≠ 0 from hne0) (pow_ne_zero depth hd'))
  have normCommon : normalizedLogNorm common = (t:ℝ) * (normalizedLogNorm origDen +
      (depth:ℝ) * ∑ r ∈ s, normalizedLogNorm (baseDen r)) := by
    let aux := (∏ r ∈ s, baseDen r)^depth
    have hnaux : aux ≠ ⊥ := by
      change (∏ r ∈ s, baseDen r)^depth ≠ 0
      exact pow_ne_zero depth (Finset.prod_ne_zero_iff.mpr hneD)
    have h1 : (Ideal.absNorm origDen : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hne0)
    have h2 : (Ideal.absNorm aux : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hnaux)
    rw [← normalizedLogNorm_prod_pow baseDen s depth hneD]
    change normalizedLogNorm ((origDen * aux)^t) =
      (t:ℝ) * (normalizedLogNorm origDen + normalizedLogNorm aux)
    unfold normalizedLogNorm
    rw [map_pow,map_mul,Nat.cast_pow,Nat.cast_mul,Real.log_pow,Real.log_mul h1 h2,
      mul_div_assoc,add_div]
  have oc (r : U) (c : V) : IdealClears shared (original r c) :=
    (clear0 r c).restrict Ideal.mul_le_left
  have sc (v : ↥places) (l : L) (r : U) (c : V) : IdealClears shared (sample v.val l r c) := by
    rw [hsample v l r c]
    exact (idealClearsPaths baseDen s (paths v l (r,c)) len (factors v l (r,c)) depth
      (hlen v l (r,c)) (hf v l (r,c))).restrict Ideal.mul_le_right
  refine ⟨hcommon,normCommon,?_,?_,?_,?_⟩
  · intro j
    exact idealClearsFinProduct (D:=shared) (n:=t) (fun k => original (j.1 k) (j.2 k))
      (fun k => oc (j.1 k) (j.2 k))
  · intro v hv l j
    exact idealClearsFinProduct (D:=shared) (n:=t) (fun k => sample v l (j.1 k) (j.2 k))
      (fun k => sc ⟨v,hv⟩ l (j.1 k) (j.2 k))
  · have hl2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    obtain ⟨powers,base,hbase,hpbase,disc⟩ := original_prime_data p q t places hsmax hn0
      hover K embed hnorm P (H₀ * Real.log 2) w hp0 hw
      (by simpa only [mul_div_cancel_right₀ _ hl2] using fitting)
    obtain ⟨env,allσ⟩ := joint_sample original origDen hne0 clear0 H₀ height0 hH₀ X₀ hx₀
    obtain ⟨realErr,allErr⟩ := original_frob t original Araw (fun _ => rfl) σ₀ target
      reference href hentry X₀ hx₀ Z₀ hz₀
      (B := 1 + Real.sqrt (Fintype.card (U × V)) * (2:ℝ)^H₀)
      (by exact le_add_of_nonneg_right (by positivity)) (by positivity)
      (fun σ => (allσ σ).trans (le_add_of_nonneg_left zero_le_one)) approx
    obtain ⟨ξ,hξ,outside,err⟩ := original_select fw q t places powers hsmax hn0 K embed
      hint hunit base hbase P hpbase original Araw (fun _ => rfl) env disc σ₀ hne
      reference realErr allErr
    have inside (v : ↥places) (x : F) (hx' : ‖embed v x‖ ≤ 1) : x ∈ nodeRing F v.val := by
      have step := nodeRing_hr (prime v) (embed v) (compat v) x hx'
      rwa [hprime v] at step
    obtain ⟨c,res⟩ := all_fit_residual places (nodeRing F) K embed hdense ultra inside
      Araw Traw q ξ P hq hξ (two_norm p q places K embed hover hnorm hunit) coeff
      (by intro v j; simpa only [Araw,Traw,map_prod] using hfit v j)
    exact ⟨ξ,c,hξ,outside,res,err.trans charge⟩
  · intro good coord width ref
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
    have trunc : U29PhysicalTruncationData (I:=I) (H:=H) (rows:=m) (n:=n) (N:=N) (ℓ:=ℓ)
        seq i C₀ stage (seq i ^ C₀) digits t A ρ places reps Y lift Zpre
          ((2:ℝ)^(P*R^(b+2+C+2))) q G :=
      packet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨conj,symm,exactModel,err,grid,multiples,weights,trace,total,_⟩ := packet
    exact ⟨Y,lift,G,Zpre,conj,symm,exactModel,err,grid,multiples,weights,trace,total,trunc⟩

#print axioms n4Trace

/-- At the larger of the two admissible cap exponents, specialize the
corresponding exclusion to the unpowered relative Frobenius hypothesis. -/
theorem n4TraceExclusion {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (b C : ℝ) (growth degree : ℕ) (cost : ℝ) :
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
    (hdegree : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (seq i : ℝ)^degree)
    (hcost : H₀ ≤ (seq i : ℝ) * R^cost)
    (fitting : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (relative : Real.sqrt (∑ z : U × V, ‖σ₀ (original z.1 z.2) - stationIdentity z.1 z.2‖ ^ 2) ≤
      (2:ℝ)^(-(u^400)) * Real.sqrt (∑ z : U × V, ‖stationIdentity z.1 z.2‖ ^ 2))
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
  obtain ⟨c₁,first⟩ := abu23 paper hk ha b C growth
  obtain ⟨c₂,second⟩ := u23_original_image_exclusion paper hk ha b C growth
  refine ⟨max c₁ c₂,?_⟩
  filter_upwards [first,second,asymCharge paper hk ha cost degree] with i direct image bound
  intro P R stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu
  intro targets data plane complete extend cat terminal X fX y physical active core hwidth hn hN hgrid
  intro budget hC hbudget fw imag himag places ne A₁ A₂ hc₁ hc₂ hc₃ hc₄ U V sample₀ sample
  intro hsmax K normK embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
  intro p primeP hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hdegree hcost fitting
  intro σ₀ imaginary relative reps hdis hwgt α β baseDen s paths len factors
  intro depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
  intro hemb htensor hsize packed δ hD gap hgap hsmall model
  let reference := identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
    streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t
  have hne := imaginary σ₀
  obtain ⟨bits,positive,widthBound,_⟩ := disc_width hn hN hgrid
  have hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀ := by
    let row : U := fun _ _ => 0
    let col : V := fun _ => ⟨0,positive⟩
    refine le_trans ?_ (height0 σ₀ row col)
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (le_max_left _ _))
      (Real.log_nonneg (by norm_num)))
  let target : Matrix U V ℝ := Matrix.of fun r c => (stationIdentity r c).re
  let X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V) :=
    fun σ => WithLp.toLp 2 (fun z => σ (original z.1 z.2))
  let Z₀ : EuclideanSpace ℂ (U × V) := WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
  have hx₀ (σ : F →ₐ[ℚ] ℂ) (r : U) (c : V) : X₀ σ (r,c) = σ (original r c) := rfl
  have hz₀ (r : U) (c : V) : Z₀ (r,c) = (target r c : ℂ) := by
    change stationIdentity r c = ((stationIdentity r c).re : ℂ)
    unfold stationIdentity
    split <;> simp
  have hentry (r : U) (c : V) : ‖(target r c : ℂ)‖ ≤ 1 := by
    rw [← hz₀]
    change ‖stationIdentity r c‖ ≤ 1
    unfold stationIdentity
    split <;> simp
  have href (j : (Fin t → U) × (Fin t → V)) :
      reference j = ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    refine (stream_identity_prod (s:=m*ℓ) (d:=Fintype.card (sliceData n m N ℓ)) (t:=t) j).trans ?_
    apply Finset.prod_congr rfl
    intro k _
    exact hz₀ (j.1 k) (j.2 k)
  have approx : ‖X₀ σ₀ - Z₀‖ ≤ (2:ℝ)^(-(u^400))*‖Z₀‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact relative
  have charge := bound (m*ℓ) (Fintype.card (sliceData n m N ℓ))
    (Fintype.card (F →ₐ[ℚ] ℂ)) H₀ Z₀ bits widthBound (fieldExtras hdegree) hcost
    (fun r c => by rw [hz₀]; exact hentry r c)
  unfold B at model
  rcases le_total c₁ c₂ with hle | hle
  · rw [max_eq_right hle] at model
    exact image (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu
      targets data plane complete extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid
      budget hC hbudget fw imag himag places A₁ A₂ hc₁ hc₂ hc₃ hc₄ sample₀
      hsmax K embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
      p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
      σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
      hemb htensor hsize packed δ hD gap hgap hsmall model
  · rw [max_eq_left hle] at model
    exact direct (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu
      targets data plane complete extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid
      budget hC hbudget fw imag himag places A₁ A₂ hc₁ hc₂ hc₃ hc₄ sample₀
      hsmax K embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
      p hn0 hover hnorm hint hunit w hp0 hw origDen hne0 clear0 H₀ height0 hH₀ fitting
      σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge reps hdis hwgt baseDen s paths len factors
      depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
      hemb htensor hsize packed δ hD gap hgap hsmall model

#print axioms n4TraceExclusion
end Q484.Unnumbered20
