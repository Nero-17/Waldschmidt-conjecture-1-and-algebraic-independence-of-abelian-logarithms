import Q484.HeightFull.N7FinitePrice26
import Q484.Local.CoefficientHeight

namespace Q484.HeightFull
open NumberField Q484.Local
open scoped NumberField

theorem n7PriceSum27 {F U I : Type} [Field F] [NumberField F]
    {d J : ℕ} (baseJet : U → I → (Fin d → ℕ) → F)
    (bad : FinitePlace F → Finset I) (c : ℕ) (hc : 0 < c)
    (clear : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      ∀ a : 𝓞 F, a ∈ Ideal.span {(c : 𝓞 F)} →
        ∃ b : 𝓞 F, algebraMap (𝓞 F) F a * baseJet u i k = (b : F))
    (arch : InfinitePlace F → ℝ) :
    (∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (baseJet u i k) ≤ (l (c : F))⁻¹) ∧
    (∀ l : FinitePlace F, 0 ≤ Real.log ((l (c : F))⁻¹)) ∧
    (∀ r : Finset (FinitePlace F),
      coefficientCost r (fun l => Real.log ((l (c : F))⁻¹)) arch ≤
        Real.log c + ∑ v : InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * arch v) := by
  obtain ⟨hf, hn, cost⟩ := n7FinitePrice26 (J := J) baseJet bad c hc clear
  refine ⟨hf, hn, fun r => ?_⟩
  unfold coefficientCost
  exact add_le_add (cost r) le_rfl

#print axioms n7PriceSum27
end Q484.HeightFull
