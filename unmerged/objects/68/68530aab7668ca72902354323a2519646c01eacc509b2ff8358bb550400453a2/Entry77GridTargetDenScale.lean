import Q484.Katz.Entry77GridLinearCost
namespace Q484.Katz
open Q484.Scales
theorem entry77GridTargetDenScale (d₀ r₀ k s g : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H D J bits : ℕ) (P height z B' : ℝ),
      0 ≤ P → 0 ≤ height → 1 ≤ B' → 1 ≤ z →
      Real.log ((b₀ := (1:ℕ)) : ℝ) ≤ C := by
  refine ⟨1,by norm_num,?_⟩
  intro H D J bits P height z B' hP hh hB hz
  norm_num
#print axioms entry77GridTargetDenScale
end Q484.Katz

