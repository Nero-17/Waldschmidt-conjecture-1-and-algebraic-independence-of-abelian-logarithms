import Q484.SingleCrystal.PlacePrice
import Q484.SingleCrystal.ModelRawWords
import Q484.Quant.DiscEmbedding
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
def RawSite {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len : ℕ} (t m q : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (places : Finset (Ideal (𝓞 F))) (P radius β C D ε : ℝ)
    (endpoint : SliceArray H rows N len F)
    (term : Ideal (𝓞 F) → SliceArray H rows N len (MvPolynomial V F))
    (d : ℕ) (ii : L) (σ₀ : F →ₐ[ℚ] ℂ) (receiving : Prop) : Prop :=
  ∀ target : Prop, (∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (same : places = primesOverFinset place (𝓞 F)),
    let s := primesOverFinset place (𝓞 F)
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    ∀ (deg : ∀ v ∈ s, ∀ i j, (term v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (B : ↥s → ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B v)
    (he : receiving → ∀ v i j, ‖σ v (endpoint i j) - eval (x v)
        (MvPolynomial.map (σ v) (term v.val i j))‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
    (localPrice : ℝ)
    (charge : ↥s → ℝ)
    (hcst : ∀ v, (2 : ℝ)^localPrice * (B v * B v ^ t) ≤ (2 : ℝ) ^ charge v)
    (hq : ∀ v, charge v + q ≤ 30 * P)
    (ht : 0 < t) (cost : ℝ) (hp' : 0 < P) (hr : 2 ≤ radius)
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
    (w : ℕ) (size : ℝ) (hsz : 1 ≤ size) (hrank : (finrank ℚ F : ℝ) ≤ 2^size)
    (hw : Fintype.card (sliceData H rows N len) ≤ 2^w)
    (hbits : 3 * ((rows*len : ℕ) : ℝ) + 2 * w ≤ size)
    (hX : ∀ v ∈ s, ∀ i (τ : F →ₐ[ℚ] ℂ), ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len => τ (W v i ab.1 ab.2))‖ + 1 ≤ 2^size)
    (heps : ε ≤ (2:ℝ)^(-(P * radius^D)))
    (hcost : size + 3 * t * size ≤ P * radius^(β-1))
    (hloc : 0 ≤ localPrice)
    (den : 𝓞 F) (hden : den ≠ 0)
    (hint : ∀ i j, IsIntegral ℤ (algebraMap (𝓞 F) F den * endpoint i j))
    (hgain : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) + q -
      (localPrice / Real.logb 2 prime - 1) * Real.logb 2 (Ideal.absNorm place : ℝ) / (finrank ℚ Base : ℝ) +
      (t : ℝ) * (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
        (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (hqpos : 0 < q), target) → target

set_option maxHeartbeats 9000000 in
theorem RawSite.rows {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len t m q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {places : Finset (Ideal (𝓞 F))} {P radius β C D ε : ℝ}
    {endpoint : SliceArray H rows N len F}
    {term : Ideal (𝓞 F) → SliceArray H rows N len (MvPolynomial V F)}
    {d : ℕ} {ii : L} {σ₀ : F →ₐ[ℚ] ℂ} {receiving : Prop}
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    {sub : Submodule ℂ Space} {form : Space →L[ℂ] ℂ} {jet : Index → Space}
    [DecidablePred (pairedProlongation (F := F) L)]
    (data : RawSite t m q places P radius β C D ε endpoint term d ii σ₀ receiving)
    (hii : ii ^ 2 = -1) (hd : 0 < Fintype.card (sliceData H rows N len))
    (Y : Ideal (𝓞 F) → (V → Fin (t*d+1)) → (F →ₐ[ℚ] ℂ) →
      ((sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len → ℂ))
    (near : ∀ v ∈ places, ∀ i τ, pairedProlongation L τ →
      ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len =>
        τ (((term v).map (eval (fun a => ((i a).val : F)))) ab.1 ab.2)) - Y v i τ‖ ≤ ε)
    (network : ∀ (ξ : F)
      (err : Ideal (𝓞 F) → (V → Fin (t*d+1)) → ℝ)
      (lift : Ideal (𝓞 F) → (V → Fin (t*d+1)) → F),
      (∀ v ∈ places, ∀ i, ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(P * radius^(β + C + 2))) →
      (∀ v ∈ places, ∀ j, err v j ≤ discTraceError P radius β C D) →
      (∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter σ₀ τ‖ ≤ (2 : ℝ)^(-(q : ℤ))) →
      StationNetwork sub form jet (rows*len) (Fintype.card (sliceData H rows N len)) t m q places ξ
        (stationTensor t endpoint) (fun v i => ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob (stationRead (H := H) (m := rows) (N := N) (s := len) entryRead) t (Y v i τ)) err) :
    StationRows receiving sub form jet m := by
  apply PlacePricedRows.endpoint
  intro target build
  apply data
  intro Base _ _ _ prime _ place _ _ same s K σ deg x B hP hB hf he localPrice charge hcst hq
  intro ht cost hp' hr hsmall hprice fw k e bound hm hL hfield G hG A W T clears hbudget
  intro w size hsz hrank hw hbits hX heps hcost hloc den hden hint hgain hqpos
  rw [same] at near network
  let good := pairedProlongation (F := F) L
  let Row := sliceWords rows len × sliceEndpoint H rows N len
  let Col := sliceEndpoint H rows N len
  let X := fun v (j : V → Fin (t*d+1)) (τ : F →ₐ[ℚ] ℂ) (ab : Row × Col) => τ (W v j ab.1 ab.2)
  let δ := (2:ℝ)^(-(P * radius^D))
  have hd0 : 0 ≤ δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (mul_nonneg hP (Real.rpow_nonneg (by linarith) _)))
  have sums v hv j := disc_embedding_budget good (X v j)
    (D := D) (bits := rows*len) hsz hrank hw hbits (hX v hv j) hd0 (le_refl δ) hcost
  refine build (F := F) (V := V) (H := H) (rows := rows) (N := N) (len := len) (E := Row × Col → ℂ)
    prime place t d endpoint term deg x B P hP hB hf he q q localPrice charge hcst hq
    ii hii ht good (pairedProlongation_good (L := L)) (pairedProlongation_conj (L := L)) radius β C D cost hp' hr hsmall hprice fw hm hL hfield
    G hG clears hbudget entryRead (fun _ _ => entryRead_norm _ _) X Y (fun _ _ _ _ _ _ => rfl) hd0 hd1 ?_ (fun v hv j => (sums v hv j).1)
    (fun v hv j => (sums v hv j).2) hloc den hden hint hgain σ₀ hd hqpos ?_
  · intro v hv j τ hτ
    exact (near v hv j τ (Finset.mem_filter.mp hτ).2).trans heps
  · intro ξ center _ lift valid
    exact network ξ (fun _ _ => discTraceError P radius β C D) lift
      (fun v hv j => (valid v hv j).2) (fun _ _ _ => le_rfl) center

#print axioms RawSite.rows
end Q484.SingleCrystal
