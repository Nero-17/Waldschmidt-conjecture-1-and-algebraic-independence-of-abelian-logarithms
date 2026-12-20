import Q484.Criterion.PairedChain
import Q484.Criterion.PairedTail

namespace Q484.JointCrystal
open Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 1600000 in
theorem many_arithmetic_round {S A σ I J L : Type} [Fintype S] {B : S → Type}
    [∀ i, Fintype (B i)] [Fintype J] [Fintype L] [Nonempty L] [Nonempty A]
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
        (∑ i ∈ P.support, ‖P.coeff i‖) ≤ M),
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      ∀ (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
        (_ : ∀ k i, (p k i).natDegree ≤ e k)
        (_ : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
          radixEval r digit (radixNode k.1) (T k.2 j))
        (_ : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
          star (radixEval r digit (radixNode k.1) (T k.2 j)))
        (_ : ∀ b k, ∀ z : ℂ, z ≠ 0 →
          D * (log (φ b (fun j => ∏ i, (p k (coord (legs.symm j) i)).eval z)) / log 2) ≤ base),
        Nonempty (ModelData J rounded (value rounded) base overhead) := by
  intro digit f ha hmass
  obtain ⟨n,hn⟩ := paired_dyadic d r m u v hm f
  refine ⟨fun _ => {-(m : ℤ)},fun j _ => n j,?_⟩
  intro rounded
  constructor
  · have ht := pairedTail d r m digit f (fun j => h (coord j)) Y ε M hM ha hmass
    have eq : (fun j => (pairedTruncation d r m digit (f j)).re) = rounded := by
      funext j
      unfold digit
      rw [← hn j]
      rfl
    rw [eq] at ht
    exact ht.trans price
  · intro p e hp hz hstar main
    exact ⟨ModelData.relabel legs rounded (pairedModel t d r m digit
      (fun i => gaussianDigit_natDegree_le r (u i) (v i)) a T h p e hp hz hstar
      (coord ∘ legs.symm) (rounded ∘ legs.symm) (fun j => hn (legs.symm j))
      φ χ mult sumSites powSites D base overhead _ hD hb ho main (hv rounded))⟩

end Q484.JointCrystal
