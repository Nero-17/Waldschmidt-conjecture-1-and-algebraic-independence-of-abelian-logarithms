import Q484.Unnumbered20.SecondPaperEnvN6
import Q484.TraceComplex.Paper
import Q484.Unnumbered20.SecondEnvelopeN6
import Q484.Unnumbered20.SecondChargeN6
import Q484.TraceFull.OriginalFrob
import Q484.TraceFull.Original
open Q484.Local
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
open NumberField Q484.Division
theorem second_relativeN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound origExponent : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧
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
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (prime : ℕ) [Fact prime.Prime]
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleEnv : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (powers : Ideal (𝓞 F) → ℕ) (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (b : ↥places → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ powers v.val)
    (hP : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (scale / 3))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (origDen : Ideal (𝓞 F)) (hneDen : origDen ≠ ⊥)
    (clear : ∀ i j, IdealClears origDen (original i j))
    (origHeight : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (hOrig : H₀ ≤ (seq i:ℝ) * smoothR (seq i)^origExponent)
    (cost : discCost (enlargedIdeal q places powers) + t * H₀ ≤ -(q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = stationIdentity r d)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)
    (hqP : (q : ℝ) ≤ 2 * scale / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale)), False := by
  obtain ⟨β,hβ,run⟩ := second_paper_envN6 paper hk ha C e fieldBound E countBound hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [run, asymCharge paper hk ha origExponent (e+1),
    (tendsto_natCast_atTop_atTop.comp paper.m_top).eventually (eventually_ge_atTop fieldBound)]
    with i source charge hField
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale prime hprime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imag himag hplaces raw sample sampleEnv M hm hx exponent higher model hdim hdims
    powers nonzero K nK embed hint hunit b hb hP original hA H₀ origDen hneDen clear origHeight hH hOrig cost σ₀ hne
    X hX Z hZ approx hdense ultra inside hqP htwo coeff fit
  have hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^(e+1) := by
    rw [pow_succ, mul_comm]
    exact hf.trans (mul_le_mul_of_nonneg_right hField (by positivity))
  let d := Fintype.card (sliceData n m N ℓ)
  have hU : 40 ≤ stage := by exact_mod_cast hu
  obtain ⟨hbits,hd',_⟩ := widthExtras hdims hdim hU
  have hcharge := charge (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) H₀ Z hbits hd'
    (fieldExtras hfield) hOrig (by intro r l; rw [hZ,stationIdentity]; split <;> simp)
  let target : Matrix (Row m ℓ) (Col n m N ℓ) ℝ := Matrix.of fun r l => (stationIdentity r l).re
  have entry (r l) : (target r l : ℂ) = stationIdentity r l := by
    simp only [target,Matrix.of_apply,stationIdentity]
    split <;> simp
  have hentry (r l) : ‖(target r l : ℂ)‖ ≤ 1 := by
    rw [entry,stationIdentity]
    split <;> simp
  have href (j : StationStreams (m*ℓ) d t) :
      (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) j =
        ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simpa only [Function.comp_apply,entry] using stream_identity_prod j
  obtain ⟨env,size⟩ := joint_sample original origDen hneDen clear H₀ origHeight hH X hX
  have hl₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have h1 : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ stage)
  exact source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places scale prime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imag himag hplaces raw sample sampleEnv M hm hx exponent higher model ((2:ℝ)^(-(u^390)))
    powers nonzero K embed hint hunit b hb hP original hA (H₀ * Real.log 2) env
    (by simpa only [mul_div_cancel_right₀ _ hl₂] using cost) σ₀ hne
    target href hentry X hX Z (fun r l => (hZ r l).trans (entry r l).symm)
    (1 + Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2 : ℝ)^H₀)
    (le_add_of_nonneg_right (by positivity)) (fun σ => (size σ).trans (le_add_of_nonneg_left zero_le_one))
    approx hcharge hdense ultra inside hqP htwo coeff fit
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (pow_le_pow_right₀ h1 (by decide : 380 ≤ 390))))

#print axioms second_relativeN6
end Q484.Unnumbered20
