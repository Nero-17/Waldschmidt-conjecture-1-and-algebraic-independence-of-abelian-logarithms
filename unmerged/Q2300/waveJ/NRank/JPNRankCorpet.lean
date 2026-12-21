import Mathlib

namespace Q484.Main

/-- At one level, all good sets precede the precision choice.  The
uniform exponent C is inherited from the level-independent hypothesis. -/
theorem good_sample_minimum_and_amplification
    {V : Type} {J : V → Type} [Fintype V] [∀ v, Fintype (J v)]
    {Ω : Type} (weight : Ω → ℝ) (good : ∀ v, J v → Finset Ω)
    (R C : ℝ) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hmass : ∀ v j, R ^ (-C) ≤ ∑ w ∈ good v j, weight w) :
    ∃ δ : ℝ, 0 < δ ∧ R ^ (-C) ≤ δ ∧
      (∀ v j, δ ≤ ∑ w ∈ good v j, weight w) ∧
      (∀ B : ℝ, ∀ v j, R ^ B ≤
        R ^ (B + C) * (∑ w ∈ good v j, weight w)) ∧
      (Nonempty (Sigma J) → ∃ v j, δ = ∑ w ∈ good v j, weight w) := by
  classical
  have hr : 0 < R := zero_lt_one.trans_le hR
  have amplify : ∀ B : ℝ, ∀ v j, R ^ B ≤
      R ^ (B + C) * (∑ w ∈ good v j, weight w) := by
    intro B v j
    calc
      R ^ B = R ^ (B + C) * R ^ (-C) := by
        rw [← Real.rpow_add hr, add_neg_cancel_right]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass v j) (Real.rpow_pos_of_pos hr _).le
  by_cases h : Nonempty (Sigma J)
  · let mass : Sigma J → ℝ := fun a => ∑ w ∈ good a.1 a.2, weight w
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image Finset.univ mass
      ⟨h.some, Finset.mem_univ _⟩
    refine ⟨mass a, (Real.rpow_pos_of_pos hr _).trans_le (hmass a.1 a.2),
      hmass a.1 a.2, ?_, amplify, fun _ => ⟨a.1, a.2, rfl⟩⟩
    exact fun v j => hmin ⟨v,j⟩ (Finset.mem_univ _)
  · exact ⟨R ^ (-C), Real.rpow_pos_of_pos hr _, le_rfl, hmass, amplify,
      fun hn => (h hn).elim⟩

end Q484.Main
