import JMShiftUltra

namespace Q484.Main
open Finset

theorem shift_local_value {K ι I : Type} [NormedField K]
    [IsUltrametricDist K]
    (s : Finset ι) (u : Finset I) (index : ι → I)
    (hi : ∀ i ∈ s, index i ∈ u)
    (a aux value : ι → K)
    (hs : ∑ i ∈ s, a i * aux i * value i = 1)
    (cost c : ℝ) (proximity : I → ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ (2 : ℝ) ^ cost)
    (haux : ∀ i ∈ s, ‖aux i‖ ≤ (2 : ℝ) ^ c)
    (hv : ∀ i ∈ s, ‖value i‖ ≤ (2 : ℝ) ^ (-proximity (index i))) :
    ∃ j ∈ u, proximity j ≤ cost + c := by
  have hc : ∀ i ∈ s, ‖a i * aux i‖ ≤ (2 : ℝ) ^ (cost + c) := by
    intro i h
    rw [norm_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (ha i h) (haux i h) (norm_nonneg _)
      (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨i, h, hp⟩ := shift_ultra_term s (fun i => a i * aux i)
    value hs (cost + c) (fun i => proximity (index i)) hc hv
  exact ⟨index i, hi i h, hp⟩

end Q484.Main
#print axioms Q484.Main.shift_local_value
