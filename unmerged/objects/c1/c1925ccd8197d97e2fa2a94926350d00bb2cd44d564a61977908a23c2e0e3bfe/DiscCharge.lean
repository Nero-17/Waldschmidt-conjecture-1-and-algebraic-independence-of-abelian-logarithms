import Q484.JointCrystal.CurveWindowCharge
import Q484.SingleCrystal.DiscStation
import Q484.Quant.SmallResidual
import Q484.HeightGrid.ReceivingPaths
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 4500000 in
theorem stationCharge (receiving : Prop)
    {F V : Type} {H rows N len : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field F] [NumberField F]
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
    ∀ (t d : ℕ) (p : ∀ v, Matrix I J (MvPolynomial V (K v)))
    (hp : ∀ v i j, (p v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (nodes : ∀ v, V → Fin (t * d + 1) → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))
    (M : ∀ v, Matrix I J (K v)) (B : ↥s → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖M v i j‖ ≤ B v)

    (he : receiving → ∀ v i j, ‖M v i j - eval (x v) (p v i j)‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor (M v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor ((p v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F)
    (charge : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B v * B v ^ t) ≤ (2 : ℝ) ^ charge v)
    (hq : ∀ v, charge v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖)
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (ii : L) (hii : ii ^ 2 = -1) (ht : 0 < t)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[L] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ τ, good τ → good (conjEmbedding τ))
    (radius β C D cost : ℝ) (hp' : 0 < P) (hr : 2 ≤ radius)
    (hsmall : radius ^ (-C) * (finrank ℚ L : ℝ) < 2) (hprice : cost ≤ P * radius ^ (β - 1))
    (fw : Q484.Local.complexBallApproximation F)
    {m k e : ℕ} {bound : ℝ} (hm : 0 < m) (hL : bound ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ bound * ((m ^ k : ℕ) : ℝ) ^ e)
    (W : Ideal (RingOfIntegers F) → (V → Fin (t*d+1)) →
      Matrix (sliceWords rows len × sliceEndpoint H rows N len) (sliceEndpoint H rows N len) F)
    (hW : ∀ v ∈ s, ∀ i, T v i = stationTensor t (W v i))
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥)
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
    (hshift : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∃ u : RingOfIntegers F, u ∉ m ∧ algebraMap (RingOfIntegers F) F u * ξ ∈
        Q484.Readout.shiftIdeal q A),
    let valid := fun (v : Ideal (RingOfIntegers F)) (i : V → Fin (t*d+1)) (z : F) =>
      ‖rawVector z (T v i) - ∑ τ ∈ Finset.univ.filter good, τ z • sampleTensorFrob (stationRead coord) t (Y v i τ)‖ ≤
        (2 : ℝ) ^ (-(P * radius ^ β) + P * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(P * radius ^ D) + P * radius ^ (β + C + 2) + 2 * P * radius ^ (β - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (P * radius ^ (β + C + 2))
    ∃ data : Residues receiving F ((Fin t → I) × (Fin t → J)) q R,
      data.A = (fun j => ξ * A j / 2 ^ q) ∧ data.ξ = 2 ^ q ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        rawTraceArray data.s data.samples data.ξ data.A data.lift data.T = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  intro I J s R K σ t d p hp x nodes hnodes M B P hP hB hf he A T hA hT q ξ charge hcost hq hnorm
  intro L _ _ _ _ _ ii hii ht good _ hgood hconj radius β C D cost hp' hr hsmall hprice fw
  intro m k e bound hm hL hfield W hW G hG clears hbudget coord hc X Y site δ hd0 hd1 near bad budget hshift valid
  refine curve_window_charge receiving prime place t d p hp x nodes hnodes M B P hP hB hf he
    A T hA hT q ξ charge hcost hq hnorm valid ?_ hshift
  intro v hv i a
  dsimp only [valid]
  rw [hW v hv i]
  exact curve_window_station_select ii hii q t ht good hgood hconj P radius β C D cost
    hp' hr hsmall hprice (Q484.Division.discCover_of_fw fw) hm hL hfield (W v i)
    G hG (clears v hv i) hbudget coord hc (X v i) (Y v i) (site v hv i)
    hd0 hd1 (near v hv i) (bad v hv i) (budget v hv i) a

end Q484.SingleCrystal
