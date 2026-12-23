import Q484Recovery136
import Q484Recovery138Cond

namespace Q484.N15
open MvPolynomial Q484.Quant

theorem clearMarkedHeightActual {I A σ M : Type} [Finite I] [AddCommGroup A]
    [NormedField M] [IsUltrametricDist M]
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i, c • mark i ∈ disk i ∧ ∀ n : ℕ, c ∣ n → n • mark i ∈ disk i) ∧
      ∀ (r : ℕ) (D : ℝ), 0 < D →
        (∀ (f : MvPolynomial σ ℤ) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r →
          2 ≤ H → (∀ e, |(f.coeff e : ℝ)| ≤ H) →
          clearMarked c r f ≠ 0 ∧ (clearMarked c r f).totalDegree ≤ r ∧
          (∀ e, |((clearMarked c r f).coeff e : ℝ)| ≤ (c:ℝ)^r * H) ∧
          Real.log ((c:ℝ)^r * H) ^ D ≤
            (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D) ∧
        ∀ z : σ → M, IntegralMeasure (fun i => (c : M) * z i) r D →
          IntegralMeasure z r D := by
  obtain ⟨c,hc,hd,clear⟩ := clearMarkedActual (σ := σ) mark disk localChoice
  refine ⟨c,hc,hd,?_⟩
  intro r D hD
  refine ⟨?_,fun z h => recovery138_measure hc hD h⟩
  intro f H hf hr hH hcoeff
  obtain ⟨_,hn,_,hle,hw⟩ := clear r f hf hr
  refine ⟨hn,hle,?_⟩
  exact recovery138_height f (clearMarked c r f) hc hH hD hcoeff (fun e => (hw e).1)

#print axioms clearMarkedHeightActual
end Q484.N15
