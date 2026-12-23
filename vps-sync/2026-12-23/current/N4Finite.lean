import N4Trace
import JPath1431Cost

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

private theorem n4AllPairs (F : Type) [Field F] [NumberField F]
    (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ) :
    ∃ S : Finset (F →ₐ[ℚ] ℂ), Disjoint S (S.image conjEmbedding) ∧
      (Module.finrank ℚ F : ℝ) = 2 * (S.card : ℝ) := by
  let e := Fintype.equivFin (F →ₐ[ℚ] ℂ)
  let S := Finset.univ.filter fun σ => e σ < e (conjEmbedding σ)
  have mem (σ) : σ ∈ S ↔ e σ < e (conjEmbedding σ) := by simp [S]
  have dis : Disjoint S (S.image conjEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro σ hs ht
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp ht
    have h := (mem _).mp hs
    rw [conjEmbedding_twice τ] at h
    exact (lt_asymm ((mem τ).mp hτ)) h
  have cover : S ∪ S.image conjEmbedding = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro σ
    apply Finset.mem_union.mpr
    rcases lt_or_gt_of_ne (show e σ ≠ e (conjEmbedding σ) from
      fun h => imaginary σ (e.injective h).symm) with h | h
    · exact Or.inl ((mem σ).mpr h)
    · refine Or.inr (Finset.mem_image.mpr ⟨conjEmbedding σ,?_,conjEmbedding_involutive F σ⟩)
      rw [mem,conjEmbedding_twice σ]
      exact h
  have h := congrArg Finset.card cover
  rw [Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (conjEmbedding_involutive F).injective,
    Finset.card_univ,AlgHom.card,← two_mul] at h
  exact ⟨S,dis,by exact_mod_cast h.symm⟩

/-- A single sample is charged on the actual rectangular coordinates.
This works with the same path data at every finite place. -/
theorem n4FiniteJoint {F U V α β : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
    (M : Matrix U V F) (baseDen : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : U × V → Finset β) (len : β → ℕ)
    (x : U × V → (j : β) → Fin (len j) → F) (depth t : ℕ)
    (d a h P R b : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hne : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ d * Real.log 2)
    (hk : ∀ z, ((paths z).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ z, ∀ j ∈ paths z, len j ≤ depth)
    (hf : ∀ z, ∀ j ∈ paths z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (x z j k))
    (hx : ∀ z, ∀ j ∈ paths z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (x z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ r c, M r c = ∑ j ∈ paths (r,c), ∏ k, x (r,c) j k)
    (hden : (t:ℝ) * ((depth:ℝ) * s.card * d) ≤ P * R^b)
    (harch : (t:ℝ) * (a + (depth:ℝ) * h) ≤ P * R^b) :
    let H := (depth:ℝ) * s.card * d + (a + (depth:ℝ) * h)
    jointEnvelope (fun z => ∃ r c, M r c = z) (H * Real.log 2) ∧
      (t:ℝ) * H ≤ 2 * (P * R^b) := by
  intro H
  obtain ⟨hD,hclear,hcost,hentry⟩ :=
    path1431_cost baseDen s paths len x depth d a h ha hh hne hd hk hlen hf hx
  let X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V) :=
    fun σ => WithLp.toLp 2 (fun z => σ (M z.1 z.2))
  refine ⟨(joint_sample M _ hD ?_ H ?_ ?_ X (fun _ _ _ => rfl)).1,?_⟩
  · intro r c
    rw [hsample]
    exact hclear (r,c)
  · intro σ r c
    rw [hsample]
    exact hentry σ (r,c)
  · exact hcost.trans (le_add_of_nonneg_right (by positivity))
  · unfold H
    rw [mul_add,two_mul]
    exact add_le_add hden harch

/-- Finite-place exclusion with the trace theorem's path and numerical
budgets. The samples are chosen before the required precision. The local
coefficients are arbitrary and the models cover every embedding. -/
theorem n4Finite {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k)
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
    (hp0 : Real.logb 2 p ≤ P / 3)
    (hw : (D i : ℝ)^(-a) ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (H₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hdegree : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (seq i : ℝ)^degree)
    (hcost : H₀ ≤ (seq i : ℝ) * R^cost)
    (fitting : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ (D i : ℝ)^(-a) * (P / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (relative : Real.sqrt (∑ z : U × V, ‖σ₀ (original z.1 z.2) - stationIdentity z.1 z.2‖ ^ 2) ≤
      (2:ℝ)^(-(u^400)) * Real.sqrt (∑ z : U × V, ‖stationIdentity z.1 z.2‖ ^ 2))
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
    (models : ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 ≤ gap ∧
      Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * gap ≤ (2 : ℝ)^(-(P*R^δ)) ∧
      ∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ),
        RegisterModel H I n m N ℓ A digits ρ B budget gap ((sample₀ v j).map σ)),
    False := by
  obtain ⟨C₀,stages⟩ := n4TraceExclusion paper hk ha b C growth degree cost
  refine ⟨C₀,?_⟩
  filter_upwards [stages] with i exclusion
  intro P R stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu
  intro targets data plane complete extend cat terminal X fX y physical active core hwidth hn hN hgrid
  intro budget hC hbudget fw imag himag places ne A₁ A₂ hc₁ hc₂ hc₃ hc₄ U V sample₀ sample
  intro hsmax K normK embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
  intro p primeP hn0 hover hnorm hint hunit hp0 hw origDen hne0 clear0 H₀ height0 hdegree hcost fitting
  intro σ₀ imaginary relative α β baseDen s paths len factors
  intro depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx hsample hfield hprec hden harch
  intro hemb htensor hsize packed models
  obtain ⟨S,dis,card⟩ := n4AllPairs F imaginary
  have wt : R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * (S.card : ℝ) := by
    have hr1 : 1 ≤ R := by linarith only [hr]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      hr1 (neg_nonpos.mpr hC₁))).trans_eq card
  let δ := |b| + C + 6
  have hδ : b + 2 + C + 3 < δ := by unfold δ; linarith only [le_abs_self b]
  obtain ⟨gap,hgap,hsmall,model⟩ := models δ (by unfold δ; positivity)
  exact exclusion (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu
    targets data plane complete extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid
    budget hC hbudget fw imag himag places A₁ A₂ hc₁ hc₂ hc₃ hc₄ sample₀
    hsmax K embed hdense ultra prime hprime compat original hp hr hC₁ hq coeff hfit
    p hn0 hover hnorm hint hunit ((D i : ℝ)^(-a)) hp0 hw origDen hne0 clear0 H₀ height0 hdegree hcost fitting
    σ₀ imaginary relative (fun _ _ => S) (fun _ _ _ => dis) (fun _ _ _ => wt)
    baseDen s paths len factors depth denCost pathCost h ha₁ hh hneD hd hcount hlen hf hx
    hsample hfield hprec hden harch hemb htensor hsize packed δ hδ gap hgap hsmall
    (fun v hv j σ _ => model v hv j σ)

#print axioms n4FiniteJoint
#print axioms n4Finite
end Q484.Unnumbered20
