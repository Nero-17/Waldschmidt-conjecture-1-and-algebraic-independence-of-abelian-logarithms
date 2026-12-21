import JTreeSelector

namespace Q484.Crystal.NeroFirstCopy
open Real

theorem selector_transport_sum_J {ι X : Type} [PseudoMetricSpace X]
    (s : Finset ι) (p x y q : ι → X) (ℓ w z : ι → ℝ)
    {η U L : ℝ} (hU : 1 ≤ U)
    (hl : ∀ i ∈ s, dist (p i) (x i) ≤ η)
    (hr : ∀ i ∈ s, dist (y i) (q i) ≤ η)
    (hs : ∀ i ∈ s, dist (x i) (y i) ≤ ℓ i)
    (mesh : ∀ i ∈ s, 2 * η ≤ ℓ i)
    (length : (∑ i ∈ s, ℓ i) ≤ L)
    (zero : ∀ i ∈ s, dist (p i) (q i) = 0 → z i ≤ w i)
    (directSum : ∀ i ∈ s, 0 < dist (p i) (q i) →
      exp (z i * log 2 / dist (p i) (q i)) ≤
        exp (w i * log 2 / dist (p i) (q i)) +
        exp ((w i * log 2 - 350 * ℓ i * log U) / dist (p i) (q i))) :
    (∑ i ∈ s, z i) ≤ (∑ i ∈ s, w i) +
      2 * L * (log (1 + (U ^ (175 : ℕ))⁻¹) / log 2) := by
  have transport : ∀ i ∈ s, dist (p i) (q i) ≤
      dist (p i) (x i) + dist (x i) (y i) + dist (y i) (q i) := by
    intro i _
    exact (dist_triangle (p i) (y i) (q i)).trans
      (add_le_add (dist_triangle (p i) (x i) (y i)) le_rfl)
  have bound := selector_chain_sum_J s (fun i => dist (p i) (q i))
    (fun i => dist (p i) (x i)) (fun i => dist (x i) (y i))
    (fun i => dist (y i) (q i)) ℓ w z hU (fun _ _ => dist_nonneg)
    transport hl hr hs mesh zero directSum
  have hu : 0 < U := by linarith
  have hn : 0 ≤ log (1 + (U ^ (175 : ℕ))⁻¹) / log 2 :=
    div_nonneg (log_nonneg (by
      simpa using (show 0 ≤ (U ^ (175 : ℕ))⁻¹ by positivity)))
      (log_nonneg (by norm_num))
  exact bound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left length (by norm_num)) hn))

end Q484.Crystal.NeroFirstCopy
