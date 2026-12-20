import Q484.JointCrystal.ManyArithmeticBuild
import Q484.Criterion.NaturalNetwork
import Q484.Quant.DiscTail
namespace Q484.JointCrystal
open Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 1600000 in
theorem many_arithmetic_digits {S A σ I J L : Type} [Fintype S] {B : S → Type}
    [∀ i, Fintype (B i)] [Fintype J] [Fintype L] [Nonempty L] [Nonempty A]
    {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E)
    (t d r m : ℕ) (z : σ → ℂ) (hm : m ≤ r*d)
    (a : L → MvPolynomial σ ℤ) (T : L → I → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (coord : J → Fin t → I) (legs : J ≃ (∀ i, B i))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n*k+1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ z, value z = ⨆ b, D * (log (φ b (fun j => (z (legs.symm j) : ℂ))) / log 2))
    (Y : EuclideanSpace ℂ J) (entry mass budget : ℝ) (hM : 0 ≤ mass)
    (hB : 1 ≤ entry) (hz : ∀ i, ‖z i‖ + 2 / (2:ℝ)^r ≤ entry) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hmass : ∀ x, let Q := networkPower t a T x
      (∑ e ∈ Q.support, ‖(Q.coeff e : ℂ)‖) ≤ mass)
    (hY : Y = traceVector (fun j =>
      let y := MvPolynomial.eval₂ (Int.castRingHom ℂ) z (networkPower t a T (coord j))
      (y + star y).re))
    (price : Real.sqrt (Fintype.card J) * (2 * (mass * ((d:ℝ) * (2 / (2:ℝ)^r) * entry^d))) +
      Real.sqrt (Fintype.card J) * (2 * (mass * (2 * (2 * (r:ℝ)+1))^d) / (2:ℝ)^m) ≤ budget)
    (build : ∀ u v : σ → Fin (2*r+1) → ℤ, (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) →
      let digit := fun i => gaussianDigit r (u i) (v i)
      W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∃ (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
        (degree : ∀ k i, (p k i).natDegree ≤ e k)
        (zero : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
          radixEval r digit (radixNode k.1) (T k.2 j))
        (conjugate : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
          star (radixEval r digit (radixNode k.1) (T k.2 j)))
        , ∀ b k, ∀ z : ℂ, z ≠ 0 →
          D * (log (φ b (fun j => ∏ i, (p k (coord (legs.symm j) i)).eval z)) / log 2) ≤ base) :
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base overhead)) := by
  obtain ⟨u,v,hu,herr,hcoeff⟩ := networkDigits r z hr
  refine many_arithmetic_build W Φ Z t d r m u v hm a T h coord legs φ χ mult sumSites powSites
    D base overhead hD hb ho value hv Y _ _ budget (by positivity) price ?_ ?_ (build u v hu)
  · rw [hY]
    refine pairedSampleError (fun j => MvPolynomial.eval₂ (Int.castRingHom ℂ) z (networkPower t a T (coord j)))
      (fun j => radixEval r (fun i => gaussianDigit r (u i) (v i)) 2 (networkPower t a T (coord j))) ?_
    intro j
    refine (networkSensitivity t d r u v a T (coord j) z entry (2/(2:ℝ)^r) hB (by positivity) hz ?_ (h _)).trans ?_
    · intro i
      simpa only [radixEval, MvPolynomial.eval₂Hom_X'] using herr i
    · exact mul_le_mul_of_nonneg_right (hmass _) (by have := zero_le_one.trans hB; positivity)
  · intro j
    refine shiftedNetwork_mass _ d r (fun i => gaussianDigit r (u i) (v i)) (h (coord j)) ?_
      (fun i => gaussianDigit_natDegree_le r (u i) (v i)) hcoeff
    simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using hmass (coord j)

end Q484.JointCrystal
