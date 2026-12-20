import Q484.SingleCrystal.PlaceEndpoint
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
def PlacePricedRows (receiving : Prop)
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (sub : Submodule ℂ Space) (form : Space →L[ℂ] ℂ) (jet : Index → Space)
    (m : ℕ) : Prop :=
  ∀ target : Prop, (∀ {F V : Type} {H rows N len : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field F] [NumberField F]
     [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})],
    let I := Fin 3 → Fin (rows*len) → Fin 2
    let J := Fin 2 → Fin (Fintype.card (sliceData H rows N len))
    let s := primesOverFinset place (𝓞 F)
    let R := Q484.Upper.nodeRing F
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    let Row := sliceWords rows len × sliceEndpoint H rows N len
    let Col := sliceEndpoint H rows N len
    ∀ (t d : ℕ) (endpoint : Matrix Row Col F) (term : Ideal (𝓞 F) → Matrix Row Col (MvPolynomial V F))
    (deg : ∀ v ∈ s, ∀ i j, (term v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (B : ↥s → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B v)
    (he : receiving → ∀ v i j, ‖σ v (endpoint i j) - eval (x v)
        (MvPolynomial.map (σ v) (term v.val i j))‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
    (q prec : ℕ) (localPrice : ℝ)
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
    let W := fun (v : Ideal (𝓞 F)) (i : V → Fin (t*d+1)) => (term v).map (eval (fun a => ((i a).val : F)))
    let T := fun v i => stationTensor t (W v i)
    ∀
    (clears : ∀ v ∈ s, ∀ i u j, IdealClears G (W v i u j))
    (hbudget : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (coord : (sliceWords rows len × sliceEndpoint H rows N len) → sliceEndpoint H rows N len → E →L[ℂ] ℂ)
    (hc : ∀ u j, ‖coord u j‖ ≤ 1)
    (X Y : Ideal (RingOfIntegers F) → (V → Fin (t*d+1)) → (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ v ∈ s, ∀ i (τ : F →ₐ[ℚ] ℂ) r c, τ (W v i r c) = coord r c (X v i τ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (near : ∀ v ∈ s, ∀ i, ∀ τ ∈ Finset.univ.filter good, ‖X v i τ - Y v i τ‖ ≤ δ)
    (bad : ∀ v ∈ s, ∀ i, (∑ τ ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) * ‖X v i τ‖ ^ t) ≤
      (2 : ℝ) ^ (P * radius ^ (β - 1)))
    (budget : ∀ v ∈ s, ∀ i, (∑ τ ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) *
        (t * δ * (‖X v i τ‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * radius ^ D) + 2 * P * radius ^ (β - 1)))

    (hloc : 0 ≤ localPrice)
    (den : 𝓞 F) (hden : den ≠ 0)
    (hint : ∀ i j, IsIntegral ℤ (algebraMap (𝓞 F) F den * endpoint i j))
    (hgain : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) + q -
      (localPrice / Real.logb 2 prime - 1) * Real.logb 2 (Ideal.absNorm place : ℝ) / (finrank ℚ Base : ℝ) +
      (t : ℝ) * (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
        (Module.finrank ℚ F : ℝ) ≤ -(prec : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ),
    let valid := fun (v : Ideal (RingOfIntegers F)) (i : V → Fin (t*d+1)) (z : F) =>
      ‖rawVector z (T v i) - ∑ τ ∈ Finset.univ.filter good, τ z • sampleTensorFrob (stationRead coord) t (Y v i τ)‖ ≤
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
theorem PlacePricedRows.endpoint {receiving : Prop}
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    {sub : Submodule ℂ Space} {form : Space →L[ℂ] ℂ} {jet : Index → Space}
    {m : ℕ} (data : PlacePricedRows receiving sub form jet m) :
    StationRows receiving sub form jet m := by
  apply data
  intro F V H rows N len E _ _ _ _ _ _ Base _ _ _ prime hp place _ _
  intro I J s R K σ Row Col t d endpoint term deg x B P hP hB hf he q prec localPrice charge hcst hq
  intro L _ _ _ _ _ ii hii ht good _ hgood hconj radius β C D cost hp' hr hsmall hprice fw
  intro k e bound hm hL hfield G hG A W T clears hbudget coord hc X Y site δ hd0 hd1 near bad budget
  intro hloc den hden hint hgain σ₀ valid err hd hqpos net
  have hp1 : 1 < (prime : ℝ) := by exact_mod_cast hp.out.one_lt
  have hl : 0 < Real.logb 2 prime := div_pos (Real.log_pos hp1) (Real.log_pos (by norm_num))
  let n := ⌊localPrice / Real.logb 2 prime⌋₊
  have hn : (n : ℝ) * Real.logb 2 prime ≤ localPrice :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hloc hl.le))
  obtain ⟨hb,hprice'⟩ := station_prime_power F prime place n localPrice hn
  refine StationRows.of_place_endpoint receiving sub form jet m (F := F) (V := V) (H := H) (rows := rows) (N := N) (len := len) (E := E)
    prime place t d endpoint term deg x B P hP hB hf he q prec localPrice charge hcst hq
    ii hii ht good hgood hconj radius β C D cost hp' hr hsmall hprice fw hm hL hfield
    G hG clears hbudget coord hc X Y site hd0 hd1 near bad budget
    (fun v => place.ramificationIdx' v * n) (fun _ => (prime : 𝓞 F)^n) hb hprice'
    (den ^ t) (pow_ne_zero _ hden) ?_ ?_ σ₀ hd hqpos net
  · intro j
    have h : IsIntegral ℤ (algebraMap (𝓞 F) F (den ^ t) * stationTensor t endpoint j) := by
      rw [map_pow,stationTensor_reindex]
      simp only [pathTensor,Matrix.of_apply]
      rw [show (algebraMap (𝓞 F) F den)^t = ∏ _i : Fin t, algebraMap (𝓞 F) F den by simp,
        ← Finset.prod_mul_distrib]
      exact IsIntegral.prod _ (fun _ _ => hint _ _)
    exact ⟨⟨_,h⟩,rfl⟩
  · haveI : (Ideal.span {(prime : ℤ)}).IsMaximal := intPrime_isMaximal hp.out
    rw [station_disc_cost prime place (NeZero.ne place) _ (receive_places_maximal F place) rfl
      (receive_places_ne_bot F place) q n]
    have hv : 1 < (Ideal.absNorm place : ℝ) := by
      let v : HeightOneSpectrum (𝓞 Base) := ⟨place, inferInstance, NeZero.ne place⟩
      exact_mod_cast (show 1 < Ideal.absNorm place from HeightOneSpectrum.one_lt_absNorm v)
    have hlv : 0 < Real.logb 2 (Ideal.absNorm place : ℝ) :=
      div_pos (Real.log_pos hv) (Real.log_pos (by norm_num))
    have hfloor : localPrice / Real.logb 2 prime - 1 ≤ (n : ℝ) :=
      (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).le
    simp only [map_pow, norm_pow, Real.logb_pow, ← Finset.mul_sum]
    exact le_trans (add_le_add_left (sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfloor hlv.le)
        (Nat.cast_nonneg _)) _) _) hgain

#print axioms PlacePricedRows.endpoint
end Q484.SingleCrystal


