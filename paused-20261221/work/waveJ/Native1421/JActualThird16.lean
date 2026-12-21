import Q484.QuantFull.AllMeasureBases
namespace Q484.QuantTheta
open Q484.Quant MvPolynomial

variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M]
    [IsUltrametricDist M] {l : ι → M} {r d : ℕ} {E : ℝ}

theorem third16AllFields {K : Type} [Field K] [Algebra K M] {n : ℕ}
    (measured : measuredCoordinates (K:=K) n l)
    (hne : Nonempty ι) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (he : criticalExponent n (d*r) < E) :
  ∃ A : ℝ, 0 < A ∧
    ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d →
    ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
      0 < ‖eval l (MvPolynomial.map σ f)‖ ∧
      -Real.log ‖eval l (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E) :=
  (measured.2 hne).2 d hd r hr E he
end Q484.QuantTheta
