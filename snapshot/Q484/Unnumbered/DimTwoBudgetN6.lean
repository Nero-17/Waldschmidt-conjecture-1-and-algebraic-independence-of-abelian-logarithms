import Mathlib

namespace Q484.Unnumbered.DimTwo

/-- The paper's exponent, with w = 2 and a = 1/(100 b k). -/
theorem product_budget {D : ℝ} (hd : 1 ≤ D) (b k : ℕ) (hb : 4 ≤ b) (hk : 2 ≤ k) :
    D ^ ((1:ℝ)/4 + 2 * (1 / (100 * (b:ℝ) * k)) * k * 2) *
      (⌊D ^ ((2:ℝ)/3)⌋₊ : ℝ) ≤ D := by
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have bp : (0:ℝ) < b := by linarith
  have kp : (0:ℝ) < k := by linarith
  have hd' : 0 < D := by linarith
  have he : 2 * (1 / (100 * (b:ℝ) * k)) * k * 2 = 1 / (25 * (b:ℝ)) := by
    field_simp
    <;> ring
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (Real.rpow_nonneg hd'.le ((2:ℝ)/3))) (by positivity))
  rw [← Real.rpow_add hd']
  have hs : 1 / (25 * (b:ℝ)) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le hd
    (show (1:ℝ)/4 + 1 / (25 * (b:ℝ)) + 2/3 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)

/-- The common-side test fails already for D > 64. -/
theorem square_exceeds {D : ℝ} (hd : 64 < D) :
    D < (⌊D ^ ((2:ℝ)/3)⌋₊ : ℝ) ^ 2 := by
  have hp : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have ht : (2:ℝ) < D ^ ((1:ℝ)/6) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 64) hd
      (by norm_num : (0:ℝ) < 1/6)
    have h64 : (64:ℝ) ^ ((1:ℝ)/6) = 2 := by
      rw [show (64:ℝ) = (2:ℝ) ^ (6:ℝ) by norm_num, ← Real.rpow_mul
        (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    exact h64 ▸ h
  have hs : 1 ≤ D ^ ((1:ℝ)/2) := Real.one_le_rpow h1 (by norm_num)
  have hmul := mul_lt_mul_of_pos_right ht
    (show 0 < D ^ ((1:ℝ)/2) by positivity)
  rw [← Real.rpow_add hp, show (1:ℝ)/6 + 1/2 = 2/3 by norm_num] at hmul
  have hlo : D ^ ((1:ℝ)/2) < (⌊D ^ ((2:ℝ)/3)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (D ^ ((2:ℝ)/3))]
  have hsq : (D ^ ((1:ℝ)/2)) ^ 2 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  nlinarith

/-- The original levels D = 2^j. The cost is H times the unit length of e₃. -/
theorem level_budget (j b k : ℕ) (hj : 7 ≤ j) (hb : 4 ≤ b) (hk : 2 ≤ k) :
    let D := (2:ℝ)^j
    let H := (⌊D ^ ((2:ℝ)/3)⌋₊ : ℝ)
    D ^ ((1:ℝ)/4 + 2 * (1 / (100 * (b:ℝ) * k)) * k * 2) * H ≤ D ∧
      D < H^2 := by
  have hd : (64:ℝ) < 2^j := lt_of_lt_of_le (by norm_num : (64:ℝ) < 2^7)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
  exact ⟨product_budget (by linarith : (1:ℝ) ≤ 2^j) b k hb hk, square_exceeds hd⟩

/-- Every spanning family of the integral plane has a vector of size at least H.
It suffices to use the first two coordinates and an expansion of e₁ + H e₂. -/
theorem spanning_lower_bound {b : ℕ} (hb : 4 ≤ b) {ι : Type*} [Fintype ι]
    (H : ℕ) (v : ι → Fin b → ℤ)
    (hplane : ∀ i, v i ⟨1, by omega⟩ = H * v i ⟨0, by omega⟩)
    (c : ι → ℤ) (hspan : ∑ i, c i * v i ⟨0, by omega⟩ = 1) :
    ∃ i, H ≤ (v i ⟨1, by omega⟩).natAbs := by
  have hne : ∃ i, v i ⟨0, by omega⟩ ≠ 0 := by
    by_contra! hn
    simp [hn] at hspan
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_⟩
  rw [hplane, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hi)

#print axioms level_budget
#print axioms spanning_lower_bound
end Q484.Unnumbered.DimTwo
