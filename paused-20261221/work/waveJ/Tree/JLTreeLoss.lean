import JKTreeThreshold

namespace Q484.Crystal.NeroFirstCopy
open Real

set_option maxRecDepth 4096 in
theorem selector_total_loss_JL {ι X : Type} [PseudoMetricSpace X]
    (s : Finset ι) (p x y q : ι → X) (ℓ w z : ι → ℝ)
    {η U γ t W C c : ℝ} (hU : 2 ≤ U) (hg : γ ≤ 1)
    (hl : ∀ i ∈ s, dist (p i) (x i) ≤ η)
    (hr : ∀ i ∈ s, dist (y i) (q i) ≤ η)
    (hs : ∀ i ∈ s, dist (x i) (y i) ≤ ℓ i)
    (mesh : ∀ i ∈ s, 2 * η ≤ ℓ i)
    (length : (∑ i ∈ s, ℓ i) ≤ 1 + 2 * γ)
    (zero : ∀ i ∈ s, dist (p i) (q i) = 0 → z i ≤ w i)
    (directSum : ∀ i ∈ s, 0 < dist (p i) (q i) →
      exp (z i * log 2 / dist (p i) (q i)) ≤
        exp (w i * log 2 / dist (p i) (q i)) +
        exp ((w i * log 2 - 350 * ℓ i * log U) / dist (p i) (q i)))
    (main : (∑ i ∈ s, w i) ≤ W - t * γ / 2 + C * U)
    (growth : c * U ^ (60 : ℕ) ≤ t * γ)
    (threshold : 4 * (C + 1) ≤ c * U ^ (59 : ℕ)) :
    (∑ i ∈ s, z i) < W - t * γ / 4 := by
  have hu : 1 ≤ U := by linarith only [hU]
  have total := selector_transport_sum_J s p x y q ℓ w z hu hl hr hs mesh
    length zero directSum
  have loss := selector_strict_threshold_J hU hg total
  have small : (U ^ (100 : ℕ))⁻¹ ≤ U :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ hu)).trans hu
  have budget := mul_le_mul_of_nonneg_right threshold (zero_le_one.trans hu)
  rw [mul_assoc c, ← pow_succ] at budget
  have absorb : 4 * (C + 1) * U ≤ t * γ := budget.trans growth
  linarith only [loss, small, main, absorb]

end Q484.Crystal.NeroFirstCopy
