import JTreeInf

namespace Q484.Crystal.NeroFirstCopy
open Q484.Perimeter

theorem joining_tree_strict_budget_J25 {S : Type} (p : S → ℝ × ℝ)
    (hne : (joiningLengths25 p).Nonempty) {B c budget : ℝ}
    (gap : B + sInf (joiningLengths25 p) * c < budget) :
    ∃ (V : Type) (_ : Fintype V) (e : S ↪ V) (x : V → ℝ × ℝ) (l : ℝ),
      (∀ i, x (e i) = p i) ∧ TreeSpan x Set.univ l ∧
      sInf (joiningLengths25 p) ≤ l ∧
      B + l * c < budget ∧
      B + l * c ≤ (budget + (B + sInf (joiningLengths25 p) * c)) / 2 := by
  have hpos : 0 < (budget - (B + sInf (joiningLengths25 p) * c)) / 2 :=
    half_pos (sub_pos.mpr gap)
  have hd : 0 < |c| + 1 := by positivity
  obtain ⟨l, ⟨V, inst, e, x, hx, ht⟩, hlo, hhi⟩ :=
    joining_tree_approx_J25 p hne (div_pos hpos hd)
  refine ⟨V, inst, e, x, l, hx, ht, hlo, ?_⟩
  have h₁ := (lt_div_iff₀ hd).mp (sub_lt_iff_lt_add'.mpr hhi)
  have h₂ := mul_le_mul_of_nonneg_left
    (show c ≤ |c| + 1 by linarith [le_abs_self c]) (sub_nonneg.mpr hlo)
  constructor <;> nlinarith

#print axioms joining_tree_strict_budget_J25
end Q484.Crystal.NeroFirstCopy
