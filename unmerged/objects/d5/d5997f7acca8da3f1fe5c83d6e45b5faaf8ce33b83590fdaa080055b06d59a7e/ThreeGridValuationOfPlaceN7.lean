import Q484.MixedSlots.ThreeGridFiniteIntegralN7
namespace Q484.MixedSlots
open NumberField

theorem threeGridValuationOfPlaceN7 {K : Type*} [Field K] [NumberField K]
    (x : K) (h : ∀ w : FinitePlace K, w x ≤ 1)
    (v : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K)) :
    v.valuation K x ≤ 1 := by
  have hv := h (FinitePlace.mk v)
  rw [FinitePlace.mk_apply] at hv
  have ht := (Valued.toNormedField.norm_le_one_iff
    (Γ₀ := WithZero (Multiplicative ℤ)) (x := FinitePlace.embedding v x)).mp hv
  simpa [FinitePlace.embedding_apply] using ht

#print axioms threeGridValuationOfPlaceN7
end Q484.MixedSlots
