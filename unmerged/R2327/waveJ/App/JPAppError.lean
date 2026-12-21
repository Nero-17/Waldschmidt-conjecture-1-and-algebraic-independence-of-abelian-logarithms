import JKDecay
open Filter Real
open scoped Topology
namespace Q484.Crystal.NeroFirstCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
theorem chain_diameter_error_eventually_le_one {ι : Type*} {l : Filter ι}
    (ρ U D diam : ι → ℝ) (C B : ℝ)
    (hρ : Tendsto (fun i => ρ i * U i ^ 101) l (𝓝 0))
    (hD : ∀ᶠ i in l, 1 ≤ D i ∧ log (D i) ≤ C * U i ^ 101)
    (hd : ∀ᶠ i in l, 0 ≤ diam i ∧ diam i ≤ B) :
    ∀ᶠ i in l, ρ i * (diam i * (log (D i) / log 2)) ≤ 1 := by
  have h := hρ.abs.const_mul (B / log 2 * |C|)
  rw [abs_zero, mul_zero] at h
  filter_upwards [hd, hD, h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with i hi hdim hsmall
  change B / log 2 * |C| * |ρ i * U i ^ 101| < 1 at hsmall
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hb := hi.1.trans hi.2
  calc
    _ = diam i / log 2 * (ρ i * log (D i)) := by ring
    _ ≤ diam i / log 2 * |ρ i * log (D i)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hi.1 h₂.le)
    _ ≤ B / log 2 * |ρ i * log (D i)| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi.2 h₂.le) (abs_nonneg _)
    _ ≤ B / log 2 * (|ρ i| * |C * U i ^ 101|) := by
      rw [abs_mul (ρ i), abs_of_nonneg (Real.log_nonneg hdim.1)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdim.2.trans (le_abs_self _)) (abs_nonneg _))
        (div_nonneg hb h₂.le)
    _ = B / log 2 * |C| * |ρ i * U i ^ 101| := by simp only [abs_mul]; ring
    _ ≤ 1 := hsmall.le
end Q484.Crystal.NeroFirstCopy
