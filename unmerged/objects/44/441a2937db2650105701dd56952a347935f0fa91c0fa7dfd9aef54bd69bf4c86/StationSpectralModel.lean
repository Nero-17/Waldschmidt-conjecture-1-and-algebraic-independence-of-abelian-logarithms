import Q484.SingleCrystal.SpectralStation
import Q484.SingleCrystal.StationNetwork

namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem StationNetwork.ofPlanar (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I → E)
    {F : Type} [Field F] [NumberField F]
    (bits width copies m q : ℕ)
    {L : Type} [Fintype L] (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → L → ℝ)
    {Γ : Type*} (P : PlanarInput Γ) {U : ℝ}
    (hs : 0 < bits) (hU : 40 ≤ U) (hsize : (bits : ℝ) ≤ U)
    (hd : 0 < width) (hdU : log width / log 2 ≤ U)
    (ht : (copies : ℝ) ≤ 2 * U ^ 100) (hc : 0 < (copies : ℝ))
    {A : Type} (s : Finset A) (cost u len : A → ℝ) (C H γ : ℝ)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * (U^100)⁻¹)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hdim : C + H ≤ (bits : ℝ) + log width / log 2 + (U^100)⁻¹)
    (hgap : 1 ≤ (bits : ℝ) - 2 * H)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (htol₀ : 0 ≤ tol)
    (hnum : ((3 / log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1)
    {σ Terms J : Type} [Fintype Terms] [Nonempty Terms]
    (degree r : ℕ)
    (digitsRe digitsIm : σ → Fin (2*r+1) → ℤ) (hprecision : m ≤ r*degree)
    (weights : Terms → MvPolynomial σ ℤ) (entries : Terms → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower copies weights entries x).totalDegree ≤ degree)
    (p : PairedIndex r degree Terms → J → ℂ[X]) (e : PairedIndex r degree Terms → ℕ)
    (hp : ∀ k i, (p k i).natDegree ≤ e k)
    (hz : ∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))
    (hstar : ∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)))
    (coord : ChainEntries bits width copies → Fin copies → J)

    (base : ℝ) (hbase : 0 ≤ base)
    (ho : (P.stations hs hU hsize).scale * (log (Fintype.card (PairedIndex r degree Terms)) / log 2) ≤ overhead)
    (main : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∀ b k, ∀ z : ℂ, z ≠ 0 →
      (P.stations hs hU hsize).scale * (log (systemValue (imageSystem (P.stations hs hU hsize).chain width copies) width copies b
        (fun j => ∏ i, (p k (coord ((groupLegs bits width copies).symm j) i)).eval z)) /
        log 2) ≤ base)
    (hbaseEq : base = (copies : ℝ) * ∑ i ∈ s, cost i)

    (a₀ b₀ : ℝ)
    (N : Matrix (Fin 3 → Fin bits → Fin 2) (Fin 2 → Fin width) F)
    (horiginal : original = fun x => pathTensor N x.1 x.2)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (prec : ℕ) (M₀ η : ℝ) (hM₀ : 1 ≤ M₀) (hη : 0 ≤ η)
    (center : ∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter σ₀ τ‖ ≤ (2 : ℝ) ^ (-(prec : ℤ)))
    (hentry : ∀ (τ : F →ₐ[ℚ] ℂ) i j, ‖τ (N i j)‖ ≤ M₀)
    (hid : ∀ i j, ‖stationIdentity i j - σ₀ (N i j)‖ ≤ η)
    (hprice : Real.sqrt (Fintype.card (StationStreams bits width copies)) *
      (copies * η * (1 + η) ^ copies) + Fintype.card (F →ₐ[ℚ] ℂ) *
      (2 : ℝ) ^ (-(prec : ℤ)) *
      (Real.sqrt (Fintype.card (StationStreams bits width copies)) * M₀ ^ copies) ≤ a₀)
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (hcoeff : ∀ j : StationStreams bits width copies,
      let Q := shiftedNetwork (networkPower copies weights entries
        (coord (streamEntries bits width copies j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass)
    (happrox : ‖(∑ v ∈ places, ∑ i, model v i) - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
        (networkPower copies weights entries (coord (streamEntries bits width copies j)))
      (z + star z).re)‖ ≤ loss)
    (htail : loss + Real.sqrt (Fintype.card (StationStreams bits width copies)) *
      (2 * mass / (2 : ℝ)^m) ≤ b₀)
    (herr : a₀ + (∑ v ∈ places, ∑ i, err v i) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (budget : 1 + (P.stations hs hU hsize).scale * (Real.log 3 / Real.log 2) + overhead <
      (copies : ℝ) * γ / 2) :
    StationNetwork W Φ Z bits width copies m q places ξ original model err := by
  letI := P.inhabitedSystems
  let family := P.stations hs hU hsize
  obtain ⟨cmp, lower, hγ, slack, small⟩ := curve_station_spectral family hd hdU ht hc
    (family.diagonals_of_whole P.shared width copies)
    (family.comparison_of_whole P.comparison hd copies) hg htol₀ hD hnum
  exact StationNetwork.mk (imageSystem family.chain width copies) family.scale family.scale hc cmp
    s cost u len C H γ (U^100)⁻¹ bits (log width / log 2) (4 * γ * (U^3)⁻¹ * bits)
    hstep hu hlen hγ hdim hgap lower slack overhead tol Dhalf hD hq' degree r digitsRe
    digitsIm hprecision weights entries h p e hp hz hstar coord base family.bounds.1 hbase
    ho main hbaseEq a₀ b₀ N horiginal σ₀ hne prec M₀ η hM₀ hη center hentry hid hprice
    mass loss hmass hcoeff happrox htail herr htol hsmall small budget

#print axioms StationNetwork.ofPlanar
end Q484.SingleCrystal
