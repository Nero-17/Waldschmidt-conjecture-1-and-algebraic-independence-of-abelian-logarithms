import JExampleTraceSelect
import Q484.Criterion.CorrectedFrob
import JExampleTracePath
import Q484.ExtensionsFull.Conj
open NumberField Q484.Division IsDedekindDomain Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
theorem exampleTraceActualN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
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
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (raw : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (ε : ℝ) (hε : 0 ≤ ε)
    (model : ∀ v ∈ places, ∀ i τ, τ ∈ reps v i →
      RegisterModel H I n m N ℓ A digits ρ B budget ε ((raw v i).map τ))
    (scale radius b γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(b + 2 + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(b + 2 + γ + 2)) ≤ 2^digits)
    (a₀ : ℝ), a₀ ≤ (2:ℝ)^(-(u^380)) →
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) →
    let d := Fintype.card (sliceData n m N ℓ)
    let U := Row m ℓ
    let V := Col n m N ℓ
    let reference := identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t

    ∀ [Nonempty U] [Nonempty V] (fw : Q484.Local.complexBallApproximation F)
    (hmax : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (original : Matrix U V F)
    (sample : Ideal (𝓞 F) → L → Matrix U V F)
    (read : ∀ v j (z : U × V), sample v j z.1 z.2 =
      raw v j ((sliceCoords n m N ℓ z).1,(sliceCoords n m N ℓ z).2.1)
        (sliceCoords n m N ℓ z).2.2)
    (hp : 0 < scale) (hr : 8 ≤ radius) (hgamma : 0 ≤ γ)
    (hq : (q : ℝ) ≤ 2 * scale / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v (j : (Fin t → U) × (Fin t → V)),
      ‖(∏ k, embed v (original (j.1 k) (j.2 k))) -
        ∑ i, coeff v i * ∏ k, embed v (sample v.val i (j.1 k) (j.2 k))‖ ≤
      (2 : ℝ) ^ (-scale))
    (p : ℕ) [Fact p.Prime] (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (weightExponent : ℝ) (hp0 : Real.logb 2 p ≤ scale / 6)
    (hweight : (D i : ℝ) ^ (-weightExponent) ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (H₀ : ℝ)
    (M : ℝ) (hM : 1 ≤ M)
    (heightSum : normalizedLogNorm origDen / Real.log 2 + Real.logb 2 M ≤ H₀)
    (payField : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤
      (D i : ℝ) ^ (-weightExponent) * scale / 18)
    (payQ : (q : ℝ) ≤ (D i : ℝ) ^ (-weightExponent) * scale / 36)
    (payHeight : (t : ℝ) * H₀ ≤ (q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (target : Matrix U V ℝ) 
    (href : ∀ j, reference j = ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r s, ‖(target r s : ℂ)‖ ≤ 1)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (hfrob : ∀ σ, ‖X₀ σ‖ ≤ M)
    (Z₀ : EuclideanSpace ℂ (U × V)) (hz₀ : ∀ i j, Z₀ (i,j) = (target i j : ℂ))
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (1 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H₀) ^ t) ≤ a₀)
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hwgt : ∀ v ∈ places, ∀ i, radius ^ (-γ) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((reps v i).card : ℝ))
    {α β : Type} (baseDen : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : ↥places → L → U × V → Finset β) (len : β → ℕ)
    (factors : ↥places → L → U × V → (j : β) → Fin (len j) → F)
    (depth : ℕ) (den logCount h : ℝ) (hposA : 0 ≤ logCount) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hdenBase : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ den * Real.log 2)
    (hcount : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ logCount)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, len j ≤ depth)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, sample v.val i r c =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (hfield : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ scale * radius ^ b)
    (hprec : (q : ℝ) ≤ scale * radius ^ b)
    (hden : (t : ℝ) * ((depth : ℝ) * s.card * den) ≤ scale * radius ^ b)
    (harch : (t : ℝ) * (logCount + (depth : ℝ) * h) ≤ scale * radius ^ b)
    (hemb : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) ≤ scale * radius ^ b)
    (htensor : Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) ≤ scale * radius ^ b)
    (hsizeGrid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) *
      (2 : ℝ)^((depth : ℝ) * s.card * den + (logCount + (depth : ℝ) * h))) ≤ scale * radius ^ b)
    (packed : (2 : ℝ) ^ (1 + u ^ 390) *
       (1 + (places.card : ℝ) * Fintype.card L) ≤ (2 : ℝ) ^ (scale * radius ^ (b + 2) / 2))
    (expo : ℝ) (hD : b + 2 + γ + 3 < expo)
    (he : Real.sqrt (Fintype.card (U × V)) * ε ≤ (2 : ℝ) ^ (-(scale * radius ^ expo))), False := by
  filter_upwards [exampleTracePathN6 paper hk ha C] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal X fX y physical active core
  intro hwidth hn hN hgrid budget hC hB hd reps places ne raw ε hε model scale radius b γ hw hw' a₀ ha₀ hcard d U V reference
  intro nu nv fw hmax K kn embed hdense ultra prime hprime compat original sample read hp hr hgamma hq htwo coeff hfit p hpprime hn0 hover hnorm hint hunit weightExponent hp0 hweight origDen hne0 clear0 H₀ M hM heightSum payField payQ payHeight σ₀ hne target href hentry X₀ hx₀ hfrob Z₀ hz₀ approx charge hdis hwgt α β baseDen s paths len factors depth den logCount h hposA hh hneD hdenBase hcount hlen hf hx hsample hfield hprec hden harch hemb htensor hsizeGrid packed expo hD he
  let Y := fun (v : Ideal (𝓞 F)) (j : L) =>
    if hv : v ∈ places then Classical.choose (exampleTraceSelectN6 (reps v j)
      (hdis v hv j) (raw v j) (model v hv j)) else 0
  have sel (v) (hv : v ∈ places) (j : L) :
      (∀ σ ∈ reps v j, ∀ r c, Y v j (conjEmbedding σ) r c = star (Y v j σ r c)) ∧
      ∀ σ ∈ reps v j ∪ (reps v j).image conjEmbedding,
        RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v j σ) ∧
        ∀ r c, ‖σ (raw v j r c) - Y v j σ r c‖ ≤ ε := by
    simpa only [Y, dif_pos hv] using Classical.choose_spec
      (exampleTraceSelectN6 (reps v j) (hdis v hv j) (raw v j) (model v hv j))
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete
    extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid budget hC hB hd
    reps places Y (fun v hv j => (sel v hv j).1) (fun v hv j σ hσ => ((sel v hv j).2 σ hσ).1) scale radius b γ hw hw' a₀ ha₀ hcard
    fw hmax K embed hdense ultra prime hprime compat original sample hp hr hgamma hq htwo coeff hfit
    p hn0 hover hnorm hint hunit ((D i : ℝ) ^ (-weightExponent)) ?_ hweight origDen hne0 clear0 H₀ ?_ ?_ ?_
    σ₀ hne target href hentry X₀ hx₀ Z₀ hz₀ approx charge hdis hwgt baseDen s paths len factors
    depth den logCount h hposA hh hneD hdenBase hcount hlen hf hx hsample hfield hprec hden harch
    hemb htensor hsizeGrid packed expo hD ?_
  · linarith only [hp0, hp]
  · intro σ r c
    apply le_trans _ heightSum
    apply add_le_add le_rfl
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    refine max_le hM ?_
    rw [← hx₀ σ r c]
    exact (original_coordinate (X₀ σ) (r,c)).trans (hfrob σ)
  · have hlog : 0 ≤ Real.logb 2 M := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg hM) (Real.log_nonneg (by norm_num))
    linarith only [heightSum, hlog]
  · have hpos : 0 ≤ (D i : ℝ) ^ (-weightExponent) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    apply le_trans (b := (D i : ℝ) ^ (-weightExponent) * (scale / 6))
    · linarith only [payField, payQ, payHeight, Nat.cast_nonneg (α := ℝ) q]
    exact mul_le_mul_of_nonneg_left (by linarith only [hp0]) hpos
  · intro v hv j σ hσ
    apply le_trans _ he
    apply corrected_frob_bound _ _ hε
    intro z
    change ‖σ (sample v j z.1 z.2) - Y v j σ
      ((sliceCoords n m N ℓ z).1,(sliceCoords n m N ℓ z).2.1)
      (sliceCoords n m N ℓ z).2.2‖ ≤ ε
    rw [read v j z]
    exact ((sel v hv j).2 σ hσ).2 _ _
#print axioms exampleTraceActualN6
end Q484.Unnumbered20
