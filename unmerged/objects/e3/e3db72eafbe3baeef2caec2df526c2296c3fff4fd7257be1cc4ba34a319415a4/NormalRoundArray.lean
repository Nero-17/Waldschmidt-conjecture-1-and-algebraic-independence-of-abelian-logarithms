import Q484.Unnumbered20.RoundCommon
import Q484.Unnumbered20.NormalOverhead
import Q484.Criterion.ChainModel

namespace Q484.Unnumbered20
open Q484.TraceFull Q484.Quant Q484.Criterion Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem normal_round_array (bits width copies m : ℕ)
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
    ∀ f, targetImages targets f → ∀ (G : OrdinarySystem (ChainSites bits)) (a : ℝ),
      ProbeNormal f.cost (chainPosition bits U) G a → 0 < a →
      Nonempty (ModelData (∀ i, siteBasis bits width copies i)
        (Y ∘ (groupLegs bits width copies).symm)
        (a * (log (G.value (siteBasis bits width copies) (grouped bits width copies Y)) / log 2))
        base overhead) := by
  intro Y
  obtain ⟨n, hn⟩ := paired_dyadic degree r m digitsRe digitsIm hprecision
    (fun j => networkPower copies weights entries (coord j))
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have he : Y j = dyadicTrunc {-(m : ℤ)} (fun _ => n j) m := by
      unfold Y
      rw [← hn j]
      rfl
    rw [he]
    exact dyadicTrunc_denominator {-(m : ℤ)} (fun _ => n j) m
  · exact pairedTail degree r m (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (fun j => networkPower copies weights entries (coord (streamEntries bits width copies j)))
      (fun j => h _) model loss mass hmass happrox hcoeff
  · intro f hf G a normal ha
    have ho := (normal_round_overhead _ targets ord ext terminal tree
      (PairedIndex r degree Terms) price f hf normal).2
    have ha2 : 0 < log 2 := log_pos (by norm_num)
    have models := roundCommon bits width copies m (fun _ : Unit => a) overhead
      degree r digitsRe digitsIm hprecision weights entries h p e hp hz hstar coord
      (fun _ => G.value (siteBasis bits width copies))
      (fun _ n => G.value (fun i => Fin n → siteBasis bits width copies i))
      (fun _ => G.power _) (fun _ => G.siteSum _ _) (fun _ _ _ => G.siteSum _ _)
      base (fun _ => ha) hbase (fun _ => ho)
      (fun _ k z hz => by
        have bound := main k z hz f hf G a normal ha
        rcases (G.nonneg (siteBasis bits width copies)
          (fun j => ∏ i, (p k (coord ((groupLegs bits width copies).symm j) i)).eval z)).eq_or_lt with he | hv
        · rw [← he, log_zero, zero_div, mul_zero]
          exact hbase
        rw [← mul_div_assoc, div_le_iff₀ ha2, mul_comm a]
        exact (le_div_iff₀ ha).mp (by simpa only [log_exp] using log_le_log hv bound))
      model mass loss hmass hcoeff happrox
    refine ⟨ModelData.relabel (groupLegs bits width copies).symm _ ?_⟩
    simpa only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply] using
      Classical.choice (models.2.2 ())

#print axioms normal_round_array
end Q484.Unnumbered20

