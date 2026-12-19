import Q484.HeightFull.N7PriceSum27
import Q484.Local.CoefficientHeight

namespace Q484.HeightFull
open NumberField Q484.Local
open scoped NumberField

theorem n7PricePaid28 {F U I : Type} [Field F] [NumberField F]
    {d J : ℕ} (baseJet : U → I → (Fin d → ℕ) → F)
    (bad : FinitePlace F → Finset I) (c : ℕ) (hc : 0 < c)
    (clear : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      ∀ a : 𝓞 F, a ∈ Ideal.span {(c : 𝓞 F)} →
        ∃ b : 𝓞 F, algebraMap (𝓞 F) F a * baseJet u i k = (b : F))
    (arch : InfinitePlace F → ℝ) (H : ℝ)
    (ha : ∀ l, 0 ≤ arch l)
    (paid : (∑ v : InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * arch v) ≤
      H - Real.log c)
    {T : Type} (x : T → Fˣ)
    (hx : ∀ t, IsIntegral ℤ ((c : F) * (x t : F)) ∧
      IsIntegral ℤ ((c : F) * (x t : F)⁻¹)) :
    let f₀ := fun l : FinitePlace F => Real.log ((l (c : F))⁻¹)
    (∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (baseJet u i k) ≤ (l (c : F))⁻¹) ∧
    (∀ l, 0 ≤ f₀ l) ∧ (∀ l, 0 ≤ arch l) ∧
    (∀ r, coefficientCost r f₀ arch ≤ H) ∧
    (∀ (l : FinitePlace F) t, l (x t : F) ≤ Real.exp (f₀ l) ∧
      l ((x t : F)⁻¹) ≤ Real.exp (f₀ l)) := by
  intro f₀
  obtain ⟨hf, hn, cost⟩ := n7PriceSum27 (J := J) baseJet bad c hc clear arch
  refine ⟨hf, hn, ha, fun r => (cost r).trans ?_, ?_⟩
  · rw [add_comm]; exact le_sub_iff_add_le.mp paid
  intro l t
  have pos : 0 < l (c : F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg l _)
    (Ne.symm ((map_ne_zero l).mpr (Nat.cast_ne_zero.mpr hc.ne')))
  have bound (z : F) (hz : IsIntegral ℤ ((c : F) * z)) : l z ≤ Real.exp (f₀ l) := by
    change l z ≤ Real.exp (Real.log ((l (c : F))⁻¹))
    rw [Real.exp_log (inv_pos.mpr pos), ← one_div, le_div_iff₀ pos,
      mul_comm, ← map_mul, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F l.maximalIdeal (⟨(c : F) * z,hz⟩ : 𝓞 F)
  exact ⟨bound _ (hx t).1, bound _ (hx t).2⟩

#print axioms n7PricePaid28
end Q484.HeightFull