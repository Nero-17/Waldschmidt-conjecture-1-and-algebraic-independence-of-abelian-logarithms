import Q484.SingleCrystal.WindowLetter
open Q484.Scales Filter
import Q484.Division.MarkedAbove
import Q484.SingleCrystal.WindowRows
import Q484.Quant.StationSelectCleared
import Q484.SingleCrystal.StationEndpoint
import Q484.SingleCrystal.StationWindow
import Q484.SingleCrystal.StationRows
import Q484.Quant.DiscCharge
import Q484.Quant.LocalStationRead

set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
def LetterEndpointRows {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (limit : ℝ) (q : ℕ) (localPrice : ℝ) (receiving : Prop)
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (sub : Submodule ℂ Space) (form : Space →L[ℂ] ℂ) (jet : Index → Space)
    (m : ℕ) : Prop :=
  ∀ target : Prop, (∀ {F V : Type} {H rows N len : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field F] [NumberField F]
     [Fintype V] [DecidableEq V]
    [Algebra Base F],
    let prec := q
    let I := Fin 3 → Fin (rows*len) → Fin 2
    let J := Fin 2 → Fin (Fintype.card (sliceData H rows N len))
    let s := primesOverFinset place (𝓞 F)
    let R := Q484.Upper.nodeRing F
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    let Row := sliceWords rows len × sliceEndpoint H rows N len
    let Col := sliceEndpoint H rows N len
    ∀ (t d : ℕ) (endpoint : Matrix Row Col F) (term : Matrix Row Col (MvPolynomial V F))
    (deg : ∀ i j, (term i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (B : ↥s → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B v)
    (he : receiving → ∀ v i j, ‖σ v (endpoint i j) - eval (x v)
        (MvPolynomial.map (σ v) (term i j))‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
    
    (charge : ↥s → ℝ)
    (hcst : ∀ v, (2 : ℝ)^localPrice * (B v * B v ^ t) ≤ (2 : ℝ) ^ charge v)
    (hq : ∀ v, charge v + q ≤ 30 * P)
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (ii : L) (hii : ii ^ 2 = -1) (ht : 0 < t)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[L] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ τ, good τ → good (conjEmbedding τ))
    (radius β C D cost : ℝ) (hp' : 0 < P) (hr : 2 ≤ radius)
    (hsmall : radius ^ (-C) * (finrank ℚ L : ℝ) < 2) (hprice : cost ≤ P * radius ^ (β - 1))
    (fw : Q484.Local.complexBallApproximation F)
    {k e : ℕ} {bound : ℝ} (hm : 0 < m) (hL : bound ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ bound * ((m ^ k : ℕ) : ℝ) ^ e)
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥),
    let A := stationTensor t endpoint
    let W := fun (i : V → Fin (t*d+1)) => term.map (eval (fun a => ((i a).val : F)))
    let T := fun i => stationTensor t (W i)
    ∀
    (clears : ∀ i u j, IdealClears G (W i u j))
    (hbudget : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (coord : (sliceWords rows len × sliceEndpoint H rows N len) → sliceEndpoint H rows N len → E →L[ℂ] ℂ)
    (hc : ∀ u j, ‖coord u j‖ ≤ 1)
    (X Y : Ideal (RingOfIntegers F) → (V → Fin (t*d+1)) → (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ v ∈ s, ∀ i (τ : F →ₐ[ℚ] ℂ) r c, τ (W i r c) = coord r c (X v i τ))
    (w : ℕ) (size : ℝ) (hsz : 1 ≤ size)
    (hrank : (finrank ℚ F : ℝ) ≤ 2^size)
    (hw : Fintype.card (sliceData H rows N len) ≤ 2^w)
    (hbits : 3 * ((rows*len : ℕ) : ℝ) + 2 * w ≤ size)
    (hX : ∀ v ∈ s, ∀ i τ, ‖X v i τ‖ + 1 ≤ 2^size)
    (hletter : ∀ v ∈ s, ∀ i τ, good τ → LetterApprox (X v i τ) (Y v i τ)
      ((2 : ℝ)^(-(P * radius^D))))
    (hcost : size + 3 * t * size ≤ P * radius^(β-1))
    (den : 𝓞 F) (hden : den ≠ 0)
    (hint : ∀ i j, IsIntegral ℤ (algebraMap (𝓞 F) F den * endpoint i j))
    (hheight : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      (t : ℝ) * (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
        (Module.finrank ℚ F : ℝ) ≤ limit)
    (σ₀ : F →ₐ[ℚ] ℂ),
    let valid := fun (v : Ideal (RingOfIntegers F)) (i : V → Fin (t*d+1)) (z : F) =>
      ‖rawVector z (T i) - ∑ τ ∈ Finset.univ.filter good, τ z • sampleTensorFrob (stationRead coord) t (Y v i τ)‖ ≤
        (2 : ℝ) ^ (-(P * radius ^ β) + P * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(P * radius ^ D) + P * radius ^ (β + C + 2) + 2 * P * radius ^ (β - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (P * radius ^ (β + C + 2))
    let err := fun (_ : Ideal (RingOfIntegers F)) (_ : V → Fin (t*d+1)) =>
        (2 : ℝ) ^ (-(P * radius ^ β) + P * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(P * radius ^ D) + P * radius ^ (β + C + 2) + 2 * P * radius ^ (β - 1))
    0 < Fintype.card (sliceData H rows N len) → 0 < q →
    (∀ ξ : F, (∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter σ₀ τ‖ ≤ (2 : ℝ)^(-(prec : ℤ))) →
      (∀ v, ‖σ v ξ‖ ≤ (2 : ℝ)^localPrice) →
      ∀ lift : Ideal (RingOfIntegers F) → (V → Fin (t*d+1)) → F,
      (∀ v ∈ s, ∀ i, valid v i (lift v i)) →
      StationNetwork sub form jet (rows*len) (Fintype.card (sliceData H rows N len)) t m q s ξ A
        (fun v i => ∑ τ ∈ Finset.univ.filter good,
          τ (lift v i) • sampleTensorFrob (stationRead coord) t (Y v i τ)) err) →

    target) → target



set_option maxHeartbeats 9000000 in
theorem letterEndpointPriced {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [hp : Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {sizes degrees : ℕ → ℕ} (scale : PaperScale sizes degrees) {α a : ℝ}
    (hα : 0 < α) (ha : α < a) (c : ℝ) :
    ∀ᶠ i in atTop, ∀ {receiving : Prop}
      {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
      {sub : Submodule ℂ Space} {form : Space →L[ℂ] ℂ} {jet : Index → Space},
      LetterEndpointRows prime place ((sizes i:ℝ) * smoothR (sizes i)^c)
        (upperQ α (sizes i) (degrees i)) (precision ((a+α)/2) (sizes i) (degrees i) / 3)
        receiving sub form jet (sizes i) →
      PricedEndpointRows receiving sub form jet (sizes i) := by
  have hp1 : 1 < (prime : ℝ) := by exact_mod_cast hp.out.one_lt
  have hl : 0 < Real.logb 2 prime := div_pos (Real.log_pos hp1) (Real.log_pos (by norm_num))
  have hv : 1 < (Ideal.absNorm place : ℝ) := by
    let v : HeightOneSpectrum (𝓞 Base) := ⟨place, inferInstance, NeZero.ne place⟩
    exact_mod_cast (show 1 < Ideal.absNorm place from HeightOneSpectrum.one_lt_absNorm v)
  have hlv : 0 < Real.logb 2 (Ideal.absNorm place : ℝ) :=
    div_pos (Real.log_pos hv) (Real.log_pos (by norm_num))
  have hdB : 0 < (finrank ℚ Base : ℝ) := by exact_mod_cast finrank_pos
  filter_upwards [windowGain scale hα ha hl (div_pos hlv hdB) c] with i gain
  rw [← mul_div_assoc] at gain
  intro receiving Space Index _ _ sub form jet data target build
  apply data
  intro F V H rows N len E _ _ _ _ _ _ _ prec
  intro I J s R K σ Row Col t d endpoint term deg x B P hP hB hf he charge hcst hq
  intro L _ _ _ _ _ ii hii ht good _ hgood hconj radius β C D cost hp' hr hsmall hprice fw
  intro k e bound hm hL hfield G hG A W T clears hbudget coord hc X Y site
  intro w size hsz hrank hw hbits hX hletter hcost den hden hint hheight σ₀ valid err hd hqpos net
  let δ := (2:ℝ)^(-(P * radius^D))
  have hd0 : 0 ≤ δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (mul_nonneg hP (Real.rpow_nonneg (by linarith) _)))
  have sums (v) (hv : v ∈ s) (j) := disc_embedding_budget good (X v j)
    (D := D) (bits := rows*len) hsz hrank hw hbits (hX v hv j) hd0 (le_refl δ) hcost
  refine build (F := F) (V := V) (H := H) (rows := rows) (N := N) (len := len) (E := E)
    prime place t d endpoint term deg x B P hP hB hf he prec prec
    (precision ((a+α)/2) (sizes i) (degrees i) / 3) charge hcst hq
    ii hii ht good hgood hconj radius β C D cost hp' hr hsmall hprice fw hm hL hfield
    G hG clears hbudget coord hc X Y site hd0 hd1 ?_ (fun v hv j => (sums v hv j).1)
    (fun v hv j => (sums v hv j).2) ?_ den hden hint ?_ σ₀ hd hqpos net
  · intro v hv j τ hτ
    exact (hletter v hv j τ (Finset.mem_filter.mp hτ).2).near
  · unfold precision
    positivity
  · unfold prec
    linarith only [gain,hheight]

#print axioms letterEndpointPriced
end Q484.SingleCrystal
