import JU27Exceptional

namespace Q484.U27Actual

theorem outside_linear_zero {H B : ℕ} {z x y : ℤ}
    (hz : z ∉ exceptional H B) (hy : |y| ≤ (B : ℤ))
    (he : z * x = ((H : ℤ) + 1 + z) * y) : x = 0 ∧ y = 0 := by
  have hn : z ≠ 0 := by
    intro h
    exact hz (by simpa [h] using
      (mem_exceptional (H := H) (B := B) (a := 1) (v := 0) (one_dvd _) (by simp)))
  have hd : Int.gcd z ((H : ℤ) + 1) ∣ H + 1 := by
    have h := Int.gcd_dvd_right z ((H : ℤ) + 1)
    exact_mod_cast h
  obtain ⟨v, hv⟩ := Int.gcd_dvd_left z ((H : ℤ) + 1)
  have hlarge := outside_exceptional hz _ hd v hv
  have hne : (Int.gcd z ((H : ℤ) + 1) : ℤ) ≠ 0 := by
    intro h
    exact hn (by rw [hv, h, zero_mul])
  have hvy : v ∣ y := by
    refine ⟨Int.gcdA z ((H : ℤ) + 1) * y +
      Int.gcdB z ((H : ℤ) + 1) * (x - y), ?_⟩
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← hv]
    conv_lhs => rw [Int.gcd_eq_gcd_ab]
    linear_combination -Int.gcdB z ((H : ℤ) + 1) * he
  have hy0 : y = 0 := by
    by_contra h
    obtain ⟨w, hw⟩ := hvy
    have hw0 : w ≠ 0 := by
      intro hw0
      exact h (by rw [hw, hw0, mul_zero])
    have hw1 : 1 ≤ |w| := by
      have := abs_pos.mpr hw0
      omega
    apply (not_le_of_gt (hy.trans_lt hlarge))
    rw [hw, abs_mul]
    simpa using mul_le_mul_of_nonneg_left hw1 (abs_nonneg v)
  rw [hy0, mul_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left hn, hy0⟩

theorem outside_two_relations {H B : ℕ} {z u₁ u₂ u₃ u₄ u₅ : ℤ}
    (hz : z ∉ exceptional H B) (h₂ : |u₂| ≤ (B : ℤ)) (h₅ : |u₅| ≤ (B : ℤ))
    (he : z * u₁ = ((H : ℤ) + 1 + z) * u₂)
    (hf : z * ((H : ℤ) * u₃ + u₄) = ((H : ℤ) + 1 + z) * u₅) :
    u₂ = 0 ∧ u₅ = 0 ∧ u₁ = 0 ∧ (H : ℤ) * u₃ = -u₄ := by
  obtain ⟨a, b⟩ := outside_linear_zero hz h₂ he
  obtain ⟨c, d⟩ := outside_linear_zero hz h₅ hf
  exact ⟨b, d, a, by omega⟩

end Q484.U27Actual
