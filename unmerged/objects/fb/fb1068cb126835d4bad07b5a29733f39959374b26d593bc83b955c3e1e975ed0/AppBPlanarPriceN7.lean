import Q484.Unnumbered20.NormalRoundArray
import Q484.Unnumbered.AppBScaleInputN7
import Q484.Spectral.TargetGeometry
namespace Q484.Unnumbered20
open Q484.TraceFull Q484.Quant Q484.Criterion Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem appBPlanarPriceN7 (bits width copies m : ℕ) [Nontrivial (ChainSites bits)]
    {σ Terms J : Type} [Fintype Terms] [Nonempty Terms]
    (base overhead U L : ℝ) (hbase : 0 ≤ base)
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
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (tree : Q484.Perimeter.TreeSpan (chainPosition bits U) Set.univ L)
    (price : L * (log (Fintype.card (PairedIndex r degree Terms)) / log 2) ≤ overhead)
    (main : ∀ k, ∀ z : ℂ, z ≠ 0 → ∀ f, targetImages targets f →
      ∀ (G : OrdinarySystem (ChainSites bits)) (a : ℝ),
        ProbeNormal f.cost (chainPosition bits U) G a → 0 < a →
        G.value (siteBasis bits width copies)
          (fun j => ∏ i, (p k (coord ((groupLegs bits width copies).symm j) i)).eval z) ≤
          exp (base * log 2 / a))
    (model : EuclideanSpace ℂ (StationStreams bits width copies))
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (hcoeff : ∀ j : StationStreams bits width copies,
      let Q := shiftedNetwork (networkPower copies weights entries
        (coord (streamEntries bits width copies j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass)
    (happrox : ‖model - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
        (networkPower copies weights entries (coord (streamEntries bits width copies j)))
      (z + star z).re)‖ ≤ loss) :
    let Y := fun j : ChainEntries bits width copies =>
      (pairedTruncation degree r m (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
        (networkPower copies weights entries (coord j))).re
    (∀ j, ∃ n : ℤ, Y j = (n : ℝ) / 2 ^ m) ∧
    ‖model - traceVector (Y ∘ streamEntries bits width copies)‖ ≤
      loss + Real.sqrt (Fintype.card (StationStreams bits width copies)) *
        (2 * mass / (2 : ℝ)^m) ∧
    let Z := Y ∘ (groupLegs bits width copies).symm
    (∀ f, targetImages targets f → f.cost (ChainSites bits) (chainPosition bits U)
      (siteBasis bits width copies) (fun i => (Z i : ℂ)) ≤ base + overhead) ∧
    (∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : ChainSites bits → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤
        cartesianLength (chainPosition bits U i) (chainPosition bits U j)) →
      a * T.cost (ChainSites bits) y (siteBasis bits width copies)
        (fun i => (Z i : ℂ)) ≤ base + overhead) := by
  intro Y
  obtain ⟨dyadic,err,models⟩ := normal_round_array bits width copies m
    base overhead U L hbase degree r digitsRe digitsIm hprecision weights entries h
    p e hp hz hstar coord targets ord ext terminal tree price main model mass loss hmass hcoeff happrox
  refine ⟨dyadic,err,?_⟩
  intro Z
  have hcard : (1 : ℝ) ≤ Fintype.card (PairedIndex r degree Terms) := by
    exact_mod_cast (show 1 ≤ Fintype.card (PairedIndex r degree Terms) from Fintype.card_pos)
  have hM : 0 ≤ base + overhead :=
    add_nonneg hbase ((mul_nonneg tree.nonneg
      (div_nonneg (log_nonneg hcard) (log_nonneg (by norm_num)))).trans price)
  have planar : ∀ f, targetImages targets f → f.cost (ChainSites bits) (chainPosition bits U)
      (siteBasis bits width copies) (fun i => (Z i : ℂ)) ≤ base + overhead := by
    intro f hf
    by_cases hz₀ : (fun i => (Z i : ℂ)) = 0
    · obtain ⟨T,ht,a,g,hg⟩ := hf
      rw [hz₀,hg.value,(ord T ht).zero,mul_zero]
      exact hM
    obtain ⟨G,a,normal⟩ :=
      (targetGeometry targets ord).normal f hf (ChainSites bits) (chainPosition bits U)
    rw [normal.value _ _ hz₀]
    rcases normal.nonneg.eq_or_lt with he | ha
    · rw [← he,zero_mul]
      exact hM
    exact (Classical.choice (models f hf G a normal ha)).bound
  exact ⟨planar,(Q484.Unnumbered.appBScaleInputN7 (chainPosition bits U)
    (siteBasis bits width copies) Z targets ord ext (base + overhead)).mp planar⟩

#print axioms appBPlanarPriceN7
end Q484.Unnumbered20
