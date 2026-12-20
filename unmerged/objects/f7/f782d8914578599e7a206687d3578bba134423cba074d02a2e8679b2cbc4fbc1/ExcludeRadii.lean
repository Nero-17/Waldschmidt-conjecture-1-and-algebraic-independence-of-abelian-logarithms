import Q484.HeightGrid.ArithmeticTrace

namespace Q484.HeightGrid
noncomputable section

variable {V A I : Type} (left : V → A → ℝ) (right : V → I → ℝ) (decay : ℝ)

def gridRadii (v : V) (j : A ⊕ I) : ℝ :=
  |Sum.elim (left v) (right v) j| / (2 : ℝ) ^ (-decay)

theorem gridRadii_nonneg (v : V) (j : A ⊕ I) :
    0 ≤ gridRadii left right decay v j := by
  unfold gridRadii
  positivity

theorem gridRadii_inl (v : V) (j : A) :
    left v j ≤ gridRadii left right decay v (.inl j) * (2 : ℝ) ^ (-decay) := by
  change left v j ≤ |left v j| / (2 : ℝ) ^ (-decay) * (2 : ℝ) ^ (-decay)
  rw [div_mul_cancel₀ _ (by positivity)]
  exact le_abs_self _

theorem gridRadii_inr (v : V) (i : I) :
    right v i ≤ gridRadii left right decay v (.inr i) * (2 : ℝ) ^ (-decay) := by
  change right v i ≤ |right v i| / (2 : ℝ) ^ (-decay) * (2 : ℝ) ^ (-decay)
  rw [div_mul_cancel₀ _ (by positivity)]
  exact le_abs_self _

end
end Q484.HeightGrid
