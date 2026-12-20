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
def EndpointRows (receiving : Prop)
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
    ∀ (t d : ℕ) (endpoint : Matrix Row Col F) (term : Matrix Row Col (MvPolynomial V F))
    (deg : ∀ i j, (term i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (B : ↥s → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B v)
    (he : receiving → ∀ v i j, ‖σ v (endpoint i j) - eval (x v)
        (MvPolynomial.map (σ v) (term i j))‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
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
theorem EndpointRows.rows {receiving : Prop}
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    {sub : Submodule ℂ Space} {form : Space →L[ℂ] ℂ} {jet : Index → Space}
    {m : ℕ} (data : EndpointRows receiving sub form jet m) :
    StationRows receiving sub form jet m := by
  apply data
  exact @StationRows.of_endpoint receiving Space Index _ _ sub form jet m
end Q484.SingleCrystal

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Q484.SingleCrystal
set_option maxHeartbeats 3000000
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def WindowRows (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (F : Set (FrameWord I J (2 * degreeBound p) → ℤ)) (m : ℕ) {n : ℕ}
    (y : Node I J n) (c : Node I J n → Cross I J ℂ) (c₀ z : Cross I J K) : Prop :=
  let k := 2 * degreeBound p
  let sub := equationSpace ℂ F
  let form := frameForm (coeff p)
  let jet := physicalJet k U c (gridValue p) y
  sub ⊓ LinearMap.ker form.toLinearMap < sub →
    ∀ v : Node I J n → FrameTensor I J k, (∀ i, v i ∈ sub) → (∀ i, form (v i) = 0) →
      (∀ i, ‖jet i - v i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        EndpointRows (receivingJet p mp B c₀ z y =
          Q484.Readout.pureCoordinates k (jetDirection I J K)) sub form jet m

theorem WindowRows.station {p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ}
    {mp : MarkIndex I J → K} {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {F : Set (FrameWord I J (2 * degreeBound p) → ℤ)} {m n : ℕ}
    {y : Node I J n} {c : Node I J n → Cross I J ℂ} {c₀ z : Cross I J K}
    (h : WindowRows p mp B U F m y c c₀ z) :
    StationAt (equationSpace ℂ F) (frameForm (coeff p))
      (physicalJet (2 * degreeBound p) U c (gridValue p) y) m
      (receivingJet p mp B c₀ z y =
        Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection I J K)) := by
  intro lt v hv hz close
  exact (h lt v hv hz close).rows

#print axioms WindowRows.station
end Q484.JointCrystal
