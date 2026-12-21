import Mathlib

namespace Q484.JZTorGrid

theorem inflate {n d : ℕ} (hn : 0 < n) {L x y r : ℝ}
    (hL : 0 ≤ L) (hx : x ≤ 1 / (n : ℝ))
    (hr : r ≤ Real.sqrt d / (2 * (n : ℝ)))
    (hy : y - x ≤ L * r) :
    y < (2 + L * Real.sqrt d / 2) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    y ≤ 1 / (n : ℝ) + L * (Real.sqrt d / (2 * (n : ℝ))) := by
      linarith [mul_le_mul_of_nonneg_left hr hL]
    _ = (1 + L * Real.sqrt d / 2) / (n : ℝ) := by ring
    _ < _ := (div_lt_div_iff_of_pos_right hn').2 (by linarith)

theorem cell_subset {X : Type*} [MetricSpace X] {n d : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 ≤ L) (f : X → ℝ) (c : X)
    (hf : ∀ z, f z - f c ≤ L * dist z c) (hc : f c ≤ 1 / (n : ℝ)) :
    Metric.closedBall c (Real.sqrt d / (2 * (n : ℝ))) ⊆
      {z | f z < (2 + L * Real.sqrt d / 2) / (n : ℝ)} := by
  intro z hz
  exact inflate (d := d) hn hL hc (Metric.mem_closedBall.mp hz) (hf z)

end Q484.JZTorGrid
