import Q484.Unnumbered.AppBPlanarPriceN7
import Q484.Unnumbered.AppBUniformPriceN7
import Q484.Unnumbered20.NormalRoundArray
import Q484.Unnumbered.AppBScaleInputN7
import Q484.Spectral.TargetGeometry
namespace Q484.Unnumbered20
open Q484.TraceFull Q484.Quant Q484.Criterion Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real
open Q484.Perimeter
open scoped Classical
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 4000000 in
theorem appBPlanarUniformN8 (bits width copies m : ℕ) [Nontrivial (ChainSites bits)]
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
    let Z := Y ∘ (groupLegs bits width copies).symm
    let pos := chainPosition bits U
    let D := siteBasis bits width copies
    ∀ {I : Type} [Fintype I], Function.Injective pos →
    ∀ (support : I → Set (ChainSites bits)) (A : I → Type) [∀ i, Fintype (A i)],
    (∀ i, 0 < Fintype.card (A i)) → (∀ i, (support i).Nontrivial) →
    ∀ (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
      (G : (∀ i, D i) → ℝ) (q : ℕ),
    (∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) → 0 < q →
    ∀ {V : Type} [Fintype V] (emb : ChainSites bits ↪ V) (x : V → ℝ × ℝ),
    (∀ i, x (emb i) = pos i) →
    ∀ (v : ℕ → V) (parent : ℕ → ℕ) (n : ℕ),
    (∀ k < n, parent k ≤ k) → (∀ k < n, ∀ i ≤ k, v i ≠ v (k+1)) →
    (∀ a, ∃ i ≤ n, v i = a) →
    let len := ∑ k ∈ Finset.range n, cartesianLength (x (v (parent k))) (x (v (k+1)))
    let orig := originalIndicator support A D read
    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (pos '' support j)
    ∀ K₁ K₂ K₃ gap : ℝ, 2 ≤ U → 0 ≤ K₁ → 0 ≤ K₂ → 0 ≤ K₃ → len ≤ K₁ →
      siteDiameter pos * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K₂ * U^101 →
      frob (orig-Z-G) / frob orig * U^101 ≤ 1 / 12 →
      4 * (m : ℝ) * U^101 ≤ (q : ℝ) →
      base + overhead ≤ w - gap + K₃ * U → (K₁ + K₂ + K₃) * 4 * U < gap → False := by
  intro Y Z pos D I instI inj support A instA ha hs read G q hG hq V instV emb x hx
    v parent n prior fresh cover len orig w K₁ K₂ K₃ gap
  have rounded := appBPlanarPriceN7 bits width copies m base overhead U L hbase
    degree r digitsRe digitsIm hprecision weights entries h p e hp hz hstar coord
    targets ord ext terminal tree price main model mass loss hmass hcoeff happrox
  have hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ m :=
    fun z => rounded.1 ((groupLegs bits width copies).symm z)
  have hcard : (1 : ℝ) ≤ Fintype.card (PairedIndex r degree Terms) := by
    exact_mod_cast (show 1 ≤ Fintype.card (PairedIndex r degree Terms) from Fintype.card_pos)
  have hM : 0 ≤ base + overhead :=
    add_nonneg hbase ((mul_nonneg tree.nonneg
      (div_nonneg (log_nonneg hcard) (log_nonneg (by norm_num)))).trans price)
  intro hu hk₁ hk₂ hk₃ hl hd he hb hm hg
  refine Q484.Unnumbered.appBUniformPriceN7 pos inj support A ha hs D read Z G m q
    hZ hG hq targets ord ext terminal (base + overhead) emb x hx v parent n
    prior fresh cover hM rounded.2.2.1 U K₁ K₂ K₃ gap hu hk₁ hk₂ hk₃ hl ?_ ?_ hb hm hg
  · convert hd using 1 <;> congr 8 <;> exact Subsingleton.elim _ _
  · have hf : ∀ (i j : Fintype (∀ a, D a)), @frob (∀ a, D a) i = @frob (∀ a, D a) j := by
      intro i j
      rw [Subsingleton.elim i j]
    have move : ∀ (i j : Fintype (∀ a, D a)),
        @frob _ i (orig - Z - G) / @frob _ i orig * U ^ 101 ≤ 1 / 12 →
        @frob _ j (orig - Z - G) / @frob _ j orig * U ^ 101 ≤ 1 / 12 := by
      intro i j
      rw [hf i j]
      exact id
    exact move _ _ he
#print axioms appBPlanarUniformN8
end Q484.Unnumbered20
