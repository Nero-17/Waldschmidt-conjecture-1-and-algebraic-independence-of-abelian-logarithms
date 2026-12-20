import Q484.Spectral.ImageComparison
import Q484.Spectral.SystemBounds
import Q484.Criterion.StreamReal
import Q484.JointCrystal.CurveWindowSelected
import Q484.Criterion.JetTrace

namespace Q484.JointCrystal
open Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/- Build trace data from the paired network and the chosen finite lifts. -/
set_option maxHeartbeats 4600000 in
theorem curve_window_ordinary {receiving : Prop}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I → E)
    {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : Residues receiving F (StationStreams bits width copies) q R)
    {L : Type} [Fintype L] (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → StationStreams bits width copies → F)
    (hX : rawTraceArray B.s B.samples B.ξ B.A B.lift B.T = rawTraceArray places (fun _ => Finset.univ) ξ original lift T)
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

    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → L → ℝ)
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
    (he : ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i)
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
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    Nonempty (Arithmetic W Φ Z m receiving) := by
  let φ := systemValue G width copies
  let P := planeValue φ diam
  let ideal := P (identityPower bits width copies) / (copies : ℝ)
  have hY : P (identityPower bits width copies) = (copies : ℝ) * ideal :=
    by
      unfold ideal
      field_simp
  have cmp : twoErrorAt (identityPower bits width copies) P diam delta :=
    planeComparison φ (fun b => (G b).value (fun _ => Unit))
      (fun b => (G b).mono _ _) (fun b => (G b).unit) diam hdiam _ delta atg
  obtain ⟨n,hy⟩ := paired_dyadic degree r m digitsRe digitsIm hprecision
    (fun j : ChainEntries bits width copies => networkPower copies weights entries (coord j))
  let Y := fun j => dyadicTrunc {-(m : ℤ)} (fun _ => n j) m
  have hreal : (fun j => (pairedTruncation degree r m
      (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (networkPower copies weights entries (coord j))).re) = Y := by
    funext j
    exact congrArg Complex.re (hy j).symm
  have ha : ‖traceVector (identityPower bits width copies ∘ streamEntries bits width copies) -
      rawVector ξ original‖ ≤ a₀ := by
    rw [horiginal]
    have hbnd := stream_real_bounds copies N σ₀ hM₀ hη hentry hid
    exact (originalApprox ξ _ _ σ₀ hne prec center hbnd.1 hbnd.2).trans hprice
  have hb : ‖(∑ v ∈ places, ∑ i, model v i) - traceVector ((fun j => (pairedTruncation degree r m
      (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (networkPower copies weights entries (coord j))).re) ∘ streamEntries bits width copies)‖ ≤ b₀ := (pairedTail degree r m (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
    (fun j => networkPower copies weights entries (coord (streamEntries bits width copies j)))
    (fun j => h _) _ loss mass hmass happrox hcoeff).trans htail
  rw [hreal] at hb
  have size : 0 ≤ P (identityPower bits width copies) +
      diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2) := by
    letI : Nonempty (ChainEntries bits width copies) :=
      ⟨fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)⟩
    have hcard : (1 : ℝ) ≤ (Fintype.card (ChainEntries bits width copies) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card (ChainEntries bits width copies) from Fintype.card_pos)
    exact add_nonneg (systemBounds (t := copies) G hd diam hdiam).2.1
      (mul_nonneg hdiam.le (div_nonneg (Real.log_nonneg hcard) (Real.log_pos (by norm_num)).le))
  change _ * (P (identityPower bits width copies) + _) ≤ 1 at small
  rw [hY] at size small
  refine curve_window_selected W Φ Z bits width copies hd m q hm hq R frac
    B places ξ original lift T hX (fun _ => {-(m : ℤ)}) (fun j _ => n j) Y rfl
    P diam delta cmp s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ
    hdim hgap hideal hslack overhead tol Dhalf hD hq' hY ?_
    model err a₀ b₀ ha he hb herr htol hsmall size small budget
  intro hw y hyW hyΦ hclose
  letI : Nonempty (ChainSites bits) := ⟨.inl 0⟩
  obtain ⟨_,Y',_,hy',M⟩ := pairedChainModel bits width copies degree r m
    digitsRe digitsIm hprecision weights entries h p e hp hz hstar coord φ
    (fun b n => (G b).value (fun i => Fin n → siteBasis bits width copies i))
    (fun b => (G b).power (siteBasis bits width copies))
    (fun b => (G b).siteSum (siteBasis bits width copies) (PairedIndex r degree Terms))
    (fun b n k => (G b).siteSum (fun i => Fin n → siteBasis bits width copies i) (Fin (n * k + 1)))
    diam base overhead hdiam hbase ho (main hw y hyW hyΦ hclose)
  have eq : Y' = Y := by
    funext j
    exact Complex.ofReal_injective ((hy' j).trans (hy j).symm)
  rw [eq, hbaseEq] at M
  exact M

end Q484.JointCrystal




