import JU27Sample
import JU27Large

namespace Q484.U27Actual

theorem sample_two_relations (m : ℕ) :
    let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
    let H := (2 : ℕ)^k - 1
    let B := ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊
    (exceptional H B).card ≤ (k + 1) * (2 * B + 1) ∧
    ∀ z u₁ u₂ u₃ u₄ u₅ : ℤ, z ∉ exceptional H B →
      |u₂| ≤ (B : ℤ) → |u₄| ≤ (B : ℤ) → |u₅| ≤ (B : ℤ) →
      z * u₁ = ((2 : ℤ)^k - 1 + 1 + z) * u₂ →
      z * (((2 : ℤ)^k - 1) * u₃ + u₄) = ((2 : ℤ)^k - 1 + 1 + z) * u₅ →
      u₂ = 0 ∧ u₅ = 0 ∧ u₁ = 0 ∧ ((2 : ℤ)^k - 1) * u₃ = -u₄ ∧
        (B < H → u₃ = 0 ∧ u₄ = 0) := by
  intro k H B
  have hcast : (H : ℤ) = (2 : ℤ)^k - 1 := (sample_exceptional m).1
  refine ⟨(sample_exceptional m).2.1, ?_⟩
  intro z u₁ u₂ u₃ u₄ u₅ hz h₂ h₄ h₅ he hf
  rw [← hcast] at he hf ⊢
  obtain ⟨a, b, c, d⟩ := outside_two_relations hz h₂ h₅ he hf
  refine ⟨a, b, c, d, ?_⟩
  intro hBH
  have hu : u₃ = 0 := by
    by_contra hn
    have hpos := abs_pos.mpr hn
    have hle : (H : ℤ) ≤ |(H : ℤ) * u₃| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg H)]
      simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ |u₃| by omega)
        (Int.natCast_nonneg H)
    rw [d, abs_neg] at hle
    omega
  rw [hu, mul_zero] at d
  exact ⟨hu, by omega⟩

end Q484.U27Actual
