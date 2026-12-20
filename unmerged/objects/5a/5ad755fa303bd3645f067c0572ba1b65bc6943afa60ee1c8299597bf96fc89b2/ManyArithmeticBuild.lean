import Q484.JointCrystal.ManyArithmeticRound
namespace Q484.JointCrystal
open Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 1600000 in
theorem many_arithmetic_build {S A σ I J L : Type} [Fintype S] {B : S → Type}
    [∀ i, Fintype (B i)] [Fintype J] [Fintype L] [Nonempty L] [Nonempty A]
    {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E)
    (t d r m : ℕ) (u v : σ → Fin (2*r+1) → ℤ) (hm : m ≤ r*d)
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
    (Y : EuclideanSpace ℂ J) (ε M budget : ℝ) (hM : 0 ≤ M)
    (price : ε + Real.sqrt (Fintype.card J) * (2 * M / (2 : ℝ)^m) ≤ budget) :
    let digit := fun i => gaussianDigit r (u i) (v i)
    let f := fun j => networkPower t a T (coord j)
    ∀ (_ : ‖Y - traceVector (fun j => ((radixEval r digit 2 (f j)) +
      star (radixEval r digit 2 (f j))).re)‖ ≤ ε)
      (_ : ∀ j, let P := shiftedNetwork (f j) d r digit
        (∑ i ∈ P.support, ‖P.coeff i‖) ≤ M)
    (build : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∃ (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
        (degree : ∀ k i, (p k i).natDegree ≤ e k)
        (zero : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
          radixEval r digit (radixNode k.1) (T k.2 j))
        (conjugate : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
          star (radixEval r digit (radixNode k.1) (T k.2 j)))
        , ∀ b k, ∀ z : ℂ, z ≠ 0 →
          D * (log (φ b (fun j => ∏ i, (p k (coord (legs.symm j) i)).eval z)) / log 2) ≤ base),
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base overhead)) := by
  intro digit f ha hmass build
  obtain ⟨support,coeff,herr,model⟩ := many_arithmetic_round t d r m u v hm a T h coord legs
    φ χ mult sumSites powSites D base overhead hD hb ho value hv Y ε M budget hM price ha hmass
  refine ⟨support,coeff,herr,?_⟩
  intro proper y hy hk near
  obtain ⟨p,e,hp,hz,hstar,main⟩ := build proper y hy hk near
  exact model p e hp hz hstar main

end Q484.JointCrystal
