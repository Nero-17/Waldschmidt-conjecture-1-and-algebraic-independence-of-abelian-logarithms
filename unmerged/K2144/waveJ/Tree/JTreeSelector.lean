import Selector

namespace Q484.Crystal.NeroFirstCopy
open Real

set_option maxHeartbeats 600000 in
theorem selector_chain_sum_J {ι : Type} (s : Finset ι)
    (a left step right ℓ w z : ι → ℝ) {η U : ℝ} (hU : 1 ≤ U)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (transport : ∀ i ∈ s, a i ≤ left i + step i + right i)
    (hl : ∀ i ∈ s, left i ≤ η) (hr : ∀ i ∈ s, right i ≤ η)
    (hs : ∀ i ∈ s, step i ≤ ℓ i) (mesh : ∀ i ∈ s, 2 * η ≤ ℓ i)
    (zero : ∀ i ∈ s, a i = 0 → z i ≤ w i)
    (directSum : ∀ i ∈ s, 0 < a i →
      exp (z i * log 2 / a i) ≤ exp (w i * log 2 / a i) +
        exp ((w i * log 2 - 350 * ℓ i * log U) / a i)) :
    (∑ i ∈ s, z i) ≤ (∑ i ∈ s, w i) +
      2 * (∑ i ∈ s, ℓ i) * (log (1 + (U ^ (175 : ℕ))⁻¹) / log 2) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have tree : a i ≤ ℓ i + 2 * η := by
    linarith [transport i hi, hl i hi, hr i hi, hs i hi]
  have hn : 0 ≤ ℓ i := by linarith [ha i hi, mesh i hi]
  refine selector_original_bound_U29 hU hn (ha i hi) tree (mesh i hi) (zero i hi) ?_
  intro hp
  have h := directSum i hi hp
  rw [show (w i * log 2 - 350 * ℓ i * log U) / a i =
      w i * log 2 / a i + (-350 * ℓ i * log U / a i) by ring,
      exp_add] at h
  have hf : exp ((z i - w i) * log 2 / a i) ≤
      1 + exp (-350 * ℓ i * log U / a i) := by
    rw [sub_mul, sub_div, exp_sub, div_le_iff₀ (exp_pos _)]
    convert h using 1
    ring
  have hb := log_le_log (exp_pos _) hf
  rw [log_exp, div_le_iff₀ hp] at hb
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  exact hb.trans_eq (mul_comm _ _)

end Q484.Crystal.NeroFirstCopy
