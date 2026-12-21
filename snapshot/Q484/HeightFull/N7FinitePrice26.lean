import Q484.HeightFull.N7FiniteDen25
import Q484.AddChange.IntegerCost

namespace Q484.HeightFull
open NumberField
open scoped NumberField

theorem n7FinitePrice26 {F U I : Type} [Field F] [NumberField F]
    {d J : ℕ} (baseJet : U → I → (Fin d → ℕ) → F)
    (bad : FinitePlace F → Finset I) (c : ℕ) (hc : 0 < c)
    (clear : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      ∀ a : 𝓞 F, a ∈ Ideal.span {(c : 𝓞 F)} →
        ∃ b : 𝓞 F, algebraMap (𝓞 F) F a * baseJet u i k = (b : F)) :
    (∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (baseJet u i k) ≤ (l (c : F))⁻¹) ∧
    (∀ l : FinitePlace F, 0 ≤ Real.log ((l (c : F))⁻¹)) ∧
    (∀ r : Finset (FinitePlace F),
      (∑ l ∈ r, Real.log ((l (c : F))⁻¹) / Module.finrank ℚ F) ≤ Real.log c) := by
  exact ⟨n7FiniteDen25 (J := J) baseJet bad c hc clear,
    Q484.AddChange.integerLog_nonneg c, Q484.AddChange.integerCost_le c hc⟩

#print axioms n7FinitePrice26
end Q484.HeightFull