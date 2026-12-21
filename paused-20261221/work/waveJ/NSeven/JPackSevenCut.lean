import Mathlib

namespace Q484.PackSeven

theorem shell_decay {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (q n : ℕ) (h : B * 2 ^ n ≤ r) :
    A * min 1 ((B / r) ^ q) ≤ A * ((1 / 2 : ℝ) ^ q) ^ n := by
  have hratio : B / r ≤ (1 / 2 : ℝ) ^ n := by
    rw [div_pow, one_pow]
    apply (div_le_div_iff₀ hr (by positivity : (0 : ℝ) < 2 ^ n)).mpr
    simpa only [one_mul] using h
  apply mul_le_mul_of_nonneg_left _ hA
  apply (min_le_right _ _).trans
  have hp := pow_le_pow_left₀ (div_nonneg hB hr.le) hratio q
  rw [← pow_mul, Nat.mul_comm n q, pow_mul] at hp
  exact hp

theorem shell_character_sum {ι : Type*} (S : Finset ι) (c χ : ι → ℂ)
    (r : ι → ℝ) {C η : ℝ} (H q n : ℕ) (hC : 0 ≤ C) (hη : 0 < η)
    (hr : ∀ i ∈ S, 0 < r i)
    (hs : ∀ i ∈ S, C * (q : ℝ) * 2 ^ n ≤ η * r i)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ (2 : ℝ)^H * min 1 ((C * (q : ℝ) / (η * r i)) ^ q))
    (hχ : ∀ i ∈ S, ‖χ i‖ = 1) :
    ‖∑ i ∈ S, c i * χ i‖ ≤ (S.card : ℝ) * ((2 : ℝ)^H * ((1 / 2 : ℝ)^q)^n) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, hχ i hi, mul_one]
  exact (hc i hi).trans (shell_decay (by positivity) (by positivity)
    (mul_pos hη (hr i hi)) q n (hs i hi))

theorem rounded_jet {ι : Type*} [Fintype ι]
    (c d w : ι → ℂ) (ε B : ℝ)
    (hc : ∀ i, ‖c i - d i‖ ≤ ε) (hw : ∀ i, ‖w i‖ ≤ B) :
    ‖(∑ i, c i * w i) - (∑ i, d i * w i)‖ ≤
      (Fintype.card ι : ℝ) * ε * B := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖c i * w i - d i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ε * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hc i) (hw i) (norm_nonneg _) ((norm_nonneg _).trans (hc i))
    _ = (Fintype.card ι : ℝ) * ε * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Q484.PackSeven
