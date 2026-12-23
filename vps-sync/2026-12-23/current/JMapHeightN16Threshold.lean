import Q484.Quant.Reduction
namespace Q484.Quant

theorem n16Threshold {ι M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField M] [CharZero M] [IsUltrametricDist M]
    (z : ι → M) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : M)‖ = (padicNorm p (x : ℚ) : ℝ))
    {r d₀ : ℕ} (hr : 2 ≤ r) (hd : 0 < d₀) {E : ℝ}
    (he : criticalExponent (Fintype.card ι) (d₀ * r) < E) :
    (∀ (K : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K],
      Module.finrank ℚ K ≤ d₀ → ∀ f : MvPolynomial ι K, f.totalDegree ≤ r →
        Module.finrank ℚ K * f.totalDegree ≤ d₀ * r) ∧
    (FieldMeasure z r d₀ E ∨
      Nonempty (QuantitativeInput (d₀ * r)
        (stoppingDimension (Fintype.card ι) (d₀ * r)) E z)) := by
  refine ⟨fun K _ _ _ hK f hf => Nat.mul_le_mul hK hf, ?_⟩
  have hr' : 0 < d₀ * r := Nat.mul_pos hd (by omega)
  rcases integral_or_input z hz p hp hnorm hr' he with ⟨c,hc,lower⟩ | pending
  · have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    exact Or.inl (number_field_measure z r d₀ hE hc lower)
  · exact Or.inr pending

end Q484.Quant
