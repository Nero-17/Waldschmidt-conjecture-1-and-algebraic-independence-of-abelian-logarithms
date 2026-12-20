import Q484.Scales.Absorption


namespace Q484.HeightFull
open Q484.Scales Filter
private theorem rank61grid_bound {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ≤ (m:ℝ)^2) :
    1 ≤ m^2+1 ∧ m^2+1 ≤ m^5 ∧ x < ((m^2+1:ℕ):ℝ) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · have hp : 0 < m ^ 2 := Nat.pow_pos (by omega)
    have hmul := Nat.mul_le_mul_left (m ^ 2) hm
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 3 ≤ 5))
    rw [pow_succ m 2]
    omega
  · apply lt_of_le_of_lt hx
    push_cast
    exact lt_add_one _

theorem rank61AllC {seq degree : ℕ → ℕ} (scale : PaperScale seq degree) (α γ : ℝ) :
    ∀ᶠ t in atTop,
      1 ≤ seq t ^ 2 + 1 ∧ seq t ^ 2 + 1 ≤ seq t ^ 5 ∧
      precision α (seq t) (degree t) * smoothR (seq t)^γ < ((seq t ^ 2 + 1 : ℕ):ℝ) ∧
      ∀ (P : ℕ → Prop), (∀ L, 1 ≤ L → L ≤ seq t ^ 5 → P L) → P (seq t ^ 2 + 1) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2), scale.precision_square α γ] with t hm hprec
  have hgrid := rank61grid_bound hm hprec
  exact ⟨hgrid.1, hgrid.2.1, hgrid.2.2, fun _ h => h _ hgrid.1 hgrid.2.1⟩
#print axioms rank61AllC
end Q484.HeightFull
