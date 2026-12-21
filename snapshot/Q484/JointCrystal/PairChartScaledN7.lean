import Q484.JointCrystal.PairChartRadiusN7
import Q484.JointCrystal.PairChartTwoN7

namespace Q484.Arch

theorem pairChartScaledN7 {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : I) (x pole : ℂ) (ε : ℝ), 0 < ε →
      8 * ε ≤ ‖x - pole‖ → ∀ (v : J → ℂ), ‖v‖ ≤ 1 →
      (∀ t : ℂ, ‖t‖ ≤ 2 * ε / M → 6 * ε ≤ ‖x + (∑ j, A i j * (t • v) j) - pole‖) ∧
      (∀ t : ℂ, ‖t‖ < 4 * ε / M → x + (∑ j, A i j * (t • v) j) ≠ pole) := by
  obtain ⟨M,hM,h⟩ := pairChartRadiusN7 A
  refine ⟨M,hM,?_⟩
  intro i x pole ε hε hx v hv
  have hs (t : ℂ) : ‖t • v‖ ≤ ‖t‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hv
  exact ⟨fun t ht => (h i x pole ε hε hx).1 _ ((hs t).trans ht),
    fun t ht => (h i x pole ε hε hx).2 _ ((hs t).trans_lt ht)⟩

theorem pairChartScaleN7 {ε M B : ℝ} {n J : ℕ}
    (hB : 0 ≤ B) (hr : 0 < 2 * ε / M)
    (hr' : 2 * ε / M ≤ 1) (hn : n ≤ J) :
    B / (2 * ε / M) ^ n ≤ B / (2 * ε / M) ^ J :=
  div_le_div_of_nonneg_left hB (by positivity)
    (pow_le_pow_of_le_one hr.le hr' hn)

#print axioms pairChartScaledN7
#print axioms pairChartScaleN7
end Q484.Arch
