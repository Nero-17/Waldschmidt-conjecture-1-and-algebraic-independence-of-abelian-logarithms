import Q484.SingleCrystal.SpectralOrdinary
import Q484.SingleCrystal.DiscCharge

namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive StationNetwork (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I → E)
    {F : Type} [Field F] [NumberField F]
    (bits width copies m q : ℕ)
    {L : Type} [Fintype L] (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → L → ℝ) : Prop where
  | mk {A : Type}
    {Systems : Type} [Nonempty Systems]
    (G : Systems → OrdinarySystem (ChainSites bits))
    (diam delta : ℝ) (hc : 0 < (copies : ℝ))
    (atg : exactComparison (identityPower bits width copies)
      (planeValue (systemValue G width copies) diam) diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ planeValue (systemValue G width copies) diam (identityPower bits width copies) / (copies : ℝ))
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q)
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

    (base : ℝ) (hdiam : 0 < diam) (hbase : 0 ≤ base)
    (ho : diam * (log (Fintype.card (PairedIndex r degree Terms)) / log 2) ≤ overhead)
    (main : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (systemValue G width copies b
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
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (planeValue (systemValue G width copies) diam (identityPower bits width copies) + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2)

theorem StationNetwork.arithmetic {receiving : Prop}
    {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ} {Z : I → E}
    {F : Type} [Field F] [NumberField F]
    {bits width copies m q : ℕ} (hd : 0 < width) (hm : 0 < m) (hq : 0 < q)
    {L : Type} [Fintype L] {places : Finset (Ideal (RingOfIntegers F))} {ξ : F}
    {original : StationStreams bits width copies → F}
    {lift : Ideal (RingOfIntegers F) → L → F}
    {T : Ideal (RingOfIntegers F) → L → StationStreams bits width copies → F}
    {model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ (StationStreams bits width copies)}
    {err : Ideal (RingOfIntegers F) → L → ℝ}
    (B : Residues receiving F (StationStreams bits width copies) q (Q484.Upper.nodeRing F))
    (hX : rawTraceArray B.s B.samples B.ξ B.A B.lift B.T = rawTraceArray places (fun _ => Finset.univ) ξ original lift T)
    (he : ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i)
    (net : StationNetwork W Φ Z bits width copies m q places ξ original model err) :
    Nonempty (Arithmetic W Φ Z m receiving) := by
  cases net with
  | mk G diam delta hc atg s cost u len C H γ ε scale data δ hstep hu hlen hγ hdim hgap
    hideal hslack overhead tol Dhalf hD hq' degree r digitsRe digitsIm hprecision weights entries
    h p e hp hz hstar coord base hdiam hbase ho main hbaseEq a₀ b₀ N horiginal σ₀ hne
    prec M₀ η hM₀ hη center hentry hid hprice mass loss hmass hcoeff happrox htail herr htol
    hsmall small budget =>
    exact curve_window_ordinary W Φ Z bits width copies hd m q (by exact_mod_cast hm) hq
      _ (Q484.Upper.nodeRing_frac F) B places ξ original lift T hX
      G diam delta hc atg s cost u len C H γ ε scale data δ hstep hu hlen hγ hdim hgap
      hideal hslack overhead tol Dhalf hD hq' degree r digitsRe digitsIm hprecision weights entries
      h p e hp hz hstar coord base hdiam hbase ho main hbaseEq model err a₀ b₀ N horiginal σ₀ hne
      prec M₀ η hM₀ hη center hentry hid hprice he mass loss hmass hcoeff happrox htail herr htol
      hsmall small budget

#print axioms StationNetwork.arithmetic
end Q484.SingleCrystal
