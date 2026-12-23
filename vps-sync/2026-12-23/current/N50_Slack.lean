import N50_Data
import Q484Recovery116
namespace Q484.Spectral
open Real Filter Topology

theorem n50_slack (ε : ℝ) (b q : ℕ)
    (hr : log (1 + 3 * ε) / log 2 + (b : ℝ) / (b + (q : ℝ)) ≤ 2/3) :
    let a := log (1 + 3 * ε) / log 2
    let c := (b : ℝ) / (b + (q : ℝ))
    ∃ l u : ℕ → ℝ, (∀ n, a < l n ∧ c < u n ∧ l n + u n < 1) ∧
      StrictAnti (fun n => l n + u n) ∧
      Tendsto (fun n => l n + u n) atTop (𝓝 (a+c)) ∧
      (a+c = 2/3 → ∀ n, 2/3 < l n + u n) := by
  intro a c
  change a + c ≤ 2/3 at hr
  let d := fun n : ℕ => (1/2 : ℝ)^n / 12
  have pos (n : ℕ) : 0 < d n := by unfold d; positivity
  have lim : Tendsto d atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa only [zero_div, d] using h.div_const (12:ℝ)
  refine ⟨fun n => a+d n,fun n => c+d n,?_,?_,?_,?_⟩
  · intro n
    have hd : d n ≤ 1/12 := div_le_div_of_nonneg_right
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (by norm_num)
    exact ⟨lt_add_of_pos_right _ (pos n),lt_add_of_pos_right _ (pos n),by linarith⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    have h : d (n+1) = d n / 2 := by unfold d; rw [pow_succ]; ring
    linarith [pos n]
  · simpa using ((tendsto_const_nhds (x := a)).add lim).add
      ((tendsto_const_nhds (x := c)).add lim)
  · intro h n
    linarith [pos n]
#print axioms n50_slack
end Q484.Spectral
