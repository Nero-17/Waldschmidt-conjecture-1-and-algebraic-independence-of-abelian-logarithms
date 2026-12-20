import Q484.SingleCrystal.ModelBudget
import Q484.Quant.StationSup
import Q484.SingleCrystal.WindowLetter


import Q484.SingleCrystal.WindowRows
import Q484.Quant.StationSelectCleared
import Q484.SingleCrystal.StationEndpoint
import Q484.SingleCrystal.StationWindow
import Q484.SingleCrystal.StationRows
import Q484.Quant.DiscCharge
import Q484.Quant.LocalStationRead

set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.Scales Filter Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare Q484.TraceFull
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
def ModelEndpointRows {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (U ef ep en nv cap : ℕ) (β C D : ℝ) (limit : ℝ) (q : ℕ) (localPrice : ℝ) (receiving : Prop)
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (sub : Submodule ℂ Space) (form : Space →L[ℂ] ℂ) (jet : Index → Space)
    (m : ℕ) : Prop :=
  ∀ target : Prop, (∀ {F V : Type} {H rows N len : ℕ} [Field F] [NumberField F]
     [Fintype V] [DecidableEq V]
    [Algebra Base F],
    let prec := q
    let radius := smoothR m
    let t := U^100
    let r := 2^U
    let big := (2:ℝ)^(m^cap)
    let I := Fin 3 → Fin (rows*len) → Fin 2
    let J := Fin 2 → Fin (Fintype.card (sliceData H rows N len))
    let s := primesOverFinset place (𝓞 F)
    let R := Q484.Upper.nodeRing F
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    let Row := sliceWords rows len × sliceEndpoint H rows N len
    let Col := sliceEndpoint H rows N len
    ∀ (d : ℕ) (endpoint : Matrix Row Col F) (term : Matrix Row Col (MvPolynomial V F))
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
    [DecidablePred (pairedProlongation (F := F) L)] (cost : ℝ) (hp' : 0 < P) (hr : 2 ≤ radius)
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
        (w : ℕ) (size : ℝ) (hsz : 1 ≤ size)
    (hrank : (finrank ℚ F : ℝ) ≤ 2^size)
    (hw : Fintype.card (sliceData H rows N len) ≤ 2^w)
    (hbits : 3 * ((rows*len : ℕ) : ℝ) + 2 * w ≤ size)
    (hX : ∀ i (τ : F →ₐ[ℚ] ℂ), ‖(fun ab : Row × Col => τ (W i ab.1 ab.2))‖ + 1 ≤ 2^size)
    (hcost : size + 3 * t * size ≤ P * radius^(β-1))
    (den : 𝓞 F) (hden : den ≠ 0)
    (hint : ∀ i j, IsIntegral ℤ (algebraMap (𝓞 F) F den * endpoint i j))
    (hheight : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      (t : ℝ) * (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
        (Module.finrank ℚ F : ℝ) ≤ limit)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (hd : 0 < Fintype.card (sliceData H rows N len)) (hqpos : 0 < q)
    {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
    (hwave : (2 : ℝ)^(P * radius^(β + C + 2)) + 2 / (2 : ℝ)^r ≤ big)
    (hwave' : (2 : ℝ)^(P * radius^(β + C + 2)) ≤ 2^r)
    {copies ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < rows*len) (hu : 40 ≤ (U:ℝ)) (hsU : ((rows*len : ℕ):ℝ) ≤ U)
    (pack : Packing (rows*len) (Fintype.card (sliceData H rows N len)) U copies (Fintype.card Rep) (Fintype.card Core) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbud : budget + 2 / (2 : ℝ)^r ≤ big)
    (hdigit : budget ≤ 2^r)
    (models : ∀ j (φ : F →ₐ[L] ℂ), RegisterModel Core Rep H rows N len copies r ρ big budget
      ((2:ℝ)^(-(P * radius^D))) ((W j).map φ))
    (hterms : Nonempty (↥s × (V → Fin (t*d+1)) × (F →ₐ[L] ℂ))),
    let family := planar.stations hs hu hsU
    ∀ (Z₀ : EuclideanSpace ℂ (I × J)),
    rows*len ≤ U → Fintype.card (sliceData H rows N len) ≤ 2^U →
    Real.log (Fintype.card (sliceData H rows N len)) / Real.log 2 ≤ U →
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ m ^ ef →
    (∀ a b, ‖Z₀ (a,b)‖ ≤ 1) → 0 ≤ family.scale → family.scale ≤ 3 →
    Fintype.card (Fin copies × (Rep × Core)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) →
    Fintype.card (↥s × (V → Fin (t*d+1)) × (F →ₐ[L] ℂ)) ≤ 2^(U^2) →
    (m:ℝ) ≤ P → s.card ≤ m^ep → t*d+1 ≤ m^en → Fintype.card V ≤ nv →
    (∀ (τ : F →ₐ[ℚ] ℂ) i j, ‖τ (stationMatrix endpoint i j)‖ ≤
      1 + Real.sqrt (Fintype.card (I × J)) * (2:ℝ)^limit) →
    (∀ i j, ‖stationIdentity i j - σ₀ (stationMatrix endpoint i j)‖ ≤
      (2:ℝ)^(-((U:ℝ)^400))*‖Z₀‖) →
    target) → target



set_option maxHeartbeats 9000000 in
theorem modelEndpointPriced {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [hp : Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {sizes degrees : ℕ → ℕ} (scale : PaperScale sizes degrees) {α a : ℝ}
    (hα : 0 < α) (ha : α < a) (c : ℝ)
    {power : ℕ} (hpower : 0 < power) {β C D : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ C) (hD : β+C+3 < D) (ef ep en nv cap : ℕ) :
    ∀ᶠ i in atTop, ∀ {receiving : Prop}
      {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
      {sub : Submodule ℂ Space} {form : Space →L[ℂ] ℂ} {jet : Index → Space},
      ModelEndpointRows prime place (auxU power (sizes i)) ef ep en nv cap β C D ((sizes i:ℝ) * smoothR (sizes i)^c)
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
  filter_upwards [windowGain scale hα ha hl (div_pos hlv hdB) c,
    StationNetwork.ofBudget scale hpower hα hβ hc hD c ef ep en nv cap] with i gain net
  rw [← mul_div_assoc] at gain
  intro receiving Space Index _ _ sub form jet data target build
  apply data
  intro F V H rows N len _ _ _ _ _ prec radius t r big
  intro I J s R K σ Row Col d endpoint term deg x B P hP hB hf he charge hcst hq
  intro L _ _ _ _ _ ii hii ht goodDec cost hp' hr hsmall hprice fw
  intro k e bound hm hL hfield G hG A W T clears hbudget
  intro w size hsz hrank hw hbits hX hcost den hden hint hheight σ₀ hne hd hqpos
  intro Core Rep _ _ _ _ hwave hwave' copies ρ Γ planar hs hu hsU pack budget hC hbud hdigit models hterms
  intro family Z₀ bits width logw hfcard hz hdiam hd3 hij htermscard hscale hv hn hi hentry hid
  let good := pairedProlongation (F := F) L
  let X := fun (j : V → Fin (t*d+1)) (τ : F →ₐ[ℚ] ℂ) (ab : Row × Col) => τ (W j ab.1 ab.2)
  let δ := (2:ℝ)^(-(P * radius^D))
  have hd0 : 0 ≤ δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (mul_nonneg hP (Real.rpow_nonneg (by linarith) _)))
  obtain ⟨Y,near,network⟩ := net (H := H) (m := rows) (N := N) (s := len)
    (n := t*d+1) (ι := V) (I := Rep) (J := Core) ii hii s P
    (one_le_pow₀ (by norm_num)) hwave hwave' sub form jet planar hs hu hsU hd pack budget hC hbud hdigit
    (fun _ => W) δ hd0 (fun _ _ => models) hterms _ Z₀ bits width logw hfcard le_rfl hz hdiam hd3
    hij htermscard hscale hv hn hi
  have sums (j) := disc_embedding_budget good (X j)
    (D := D) (bits := rows*len) hsz hrank hw hbits (hX j) hd0 (le_refl δ) hcost
  refine build (F := F) (V := V) (H := H) (rows := rows) (N := N) (len := len) (E := Row × Col → ℂ)
    prime place t d endpoint term deg x B P hP hB hf he prec prec
    (precision ((a+α)/2) (sizes i) (degrees i) / 3) charge hcst hq
    ii hii ht good (pairedProlongation_good (L := L)) (pairedProlongation_conj (L := L)) radius β C D cost hp' hr hsmall hprice fw hm hL hfield
    G hG clears hbudget entryRead (fun _ _ => entryRead_norm _ _) (fun _ => X) Y (fun _ _ _ _ _ _ => rfl) hd0 hd1 ?_ (fun v hv j => (sums j).1)
    (fun v hv j => (sums j).2) ?_ den hden hint ?_ σ₀ hd hqpos ?_
  · intro v hv j τ hτ
    exact near v hv j τ (Finset.mem_filter.mp hτ).2
  · unfold precision
    positivity
  · unfold prec
    linarith only [gain,hheight]
  · intro ξ center _ lift valid
    exact network ξ (fun _ _ => discTraceError P radius β C D) lift
      (fun v hv j => (valid v hv j).2) (fun _ _ _ => le_rfl) A (stationMatrix endpoint)
      rfl σ₀ hne center hentry hid

#print axioms modelEndpointPriced
end Q484.SingleCrystal

