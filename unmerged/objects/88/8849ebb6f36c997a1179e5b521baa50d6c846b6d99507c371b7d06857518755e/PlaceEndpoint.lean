import Q484.SingleCrystal.StationRows
import Q484.Quant.DiscCharge
import Q484.Quant.LocalStationRead

set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 9000000 in
theorem StationRows.of_place_endpoint (receiving : Prop)
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (sub : Submodule ℂ Space) (form : Space →L[ℂ] ℂ) (jet : Index → Space)
    (m : ℕ) {F V : Type} {H rows N len : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field F] [NumberField F]
     [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] :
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
    (powers : Ideal (𝓞 F) → ℕ) (b : ↥s → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ powers v.val)
    (hlocalPrice : ∀ v, 1 ≤ ‖σ v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ)^localPrice)
    (den : 𝓞 F) (hden : den ≠ 0)
    (hclear : ∀ j, ∃ z : 𝓞 F, algebraMap (𝓞 F) F den * A j = algebraMap (𝓞 F) F z)
    (hdisc : discCost (enlargedIdeal q s powers) +
      (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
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
    StationRows receiving sub form jet m := by
  intro I J s R K σ Row Col t d endpoint term deg x B P hP hB hf he q prec localPrice charge hcst hq
  intro L _ _ _ _ _ ii hii ht good _ hgood hconj radius β C D cost hp' hr hsmall hprice fw
  intro k e bound hm hL hfield G hG A W T clears hbudget coord hc X Y site δ hd0 hd1 near bad budget
  intro powers b hb hlocalPrice den hden hclear hdisc σ₀ valid err hd hqpos net
  intro target build
  refine build (F := F) (V := V) (H := H) (rows := rows) (N := N) (len := len) (E := E)
    prime place t d (fun v => (stationMatrix (term v.val)).map (MvPolynomial.map (σ v))) ?_
    x (fun v _ i => σ v (i.val : F)) ?_ (fun v => (stationMatrix endpoint).map (σ v))
    B P hP hB (fun v _ _ => hf v _ _) (fun hr v _ _ => he hr v _ _)
    A T ?_ ?_ q prec localPrice charge hcst hq
    (fun v => small_two_norm (σ v) q (discNormTwo prime _)) ii hii ht good hgood hconj
    radius β C D cost hp' hr hsmall hprice fw hm hL hfield W (fun _ _ _ => rfl)
    G hG clears hbudget coord hc X Y site hd0 hd1 near bad budget powers b hb
    hlocalPrice den hden hclear hdisc σ₀ hd hqpos net
  · intro v i j
    simp only [Matrix.map_apply, stationMatrix]
    let c := sliceCoords H rows N len (i,j)
    refine le_trans ?_ (deg v.val v.property (c.1,c.2.1) c.2.2)
    exact Finset.sup_mono (MvPolynomial.support_map_subset ..)
  · intro v a i j hij
    exact Fin.ext (Nat.cast_injective (RingHom.injective (σ v) hij))
  · intro v ij
    simp only [A, stationTensor, pathTensor, Matrix.of_apply, Matrix.map_apply, map_prod]
    rfl
  · intro v a ij
    simp only [T, W, stationTensor, pathTensor, Matrix.of_apply, Matrix.map_apply,
      stationMatrix, map_prod]
    exact Finset.prod_congr rfl fun _ _ => pathEvalMap (σ v) (fun u => ((a u).val : F)) _

#print axioms StationRows.of_place_endpoint
end Q484.SingleCrystal
