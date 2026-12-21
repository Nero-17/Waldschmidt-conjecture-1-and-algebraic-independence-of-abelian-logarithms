import JPackSevenShell

namespace Q484.PackSeven

theorem parts_to_character_shell {d : ℕ} (S : Finset (Fin d → ℤ))
    (f : (Fin d → ℤ) → ℕ → ℂ) (z χ : (Fin d → ℤ) → ℂ)
    (H q h L : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbox : ∀ u ∈ S, ∀ i, -((2^(h+1)*L : ℕ) : ℤ) ≤ u i ∧ u i ≤ ((2^(h+1)*L : ℕ) : ℤ))
    (hshell : ∀ u ∈ S, B * 2 ^ h ≤ ‖z u‖)
    (hz : ∀ u ∈ S, 0 < ‖z u‖)
    (hχ : ∀ u ∈ S, ‖χ u‖ = 1)
    (hstep : ∀ u ∈ S, ∀ k < q, f u (k + 1) = z u * f u k)
    (htop : ∀ u ∈ S, ‖f u q‖ ≤ (2 : ℝ)^H * B ^ q)
    (hzero : ∀ u ∈ S, ‖f u 0‖ ≤ (2 : ℝ)^H) :
    ‖∑ u ∈ S, f u 0 * χ u‖ ≤
      ((4 * (L : ℝ) + 1)^d * 2^H) * ((2^d : ℝ) * (1/2 : ℝ)^q)^h := by
  have hc : (S.card : ℝ) ≤ (4 * (L : ℝ) + 1)^d * ((2 : ℝ)^d)^h := by
    exact_mod_cast shell_count S h L hbox
  calc
    _ ≤ ∑ _u ∈ S, (2 : ℝ)^H * ((1/2 : ℝ)^q)^h := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro u hu
      rw [norm_mul, hχ u hu, mul_one]
      exact (parts_bound (f u) (z u) q _ B (hstep u hu) (htop u hu)
        (hzero u hu) (hz u hu)).trans (shell_decay (by positivity) hB (hz u hu) q h (hshell u hu))
    _ = (S.card : ℝ) * ((2 : ℝ)^H * ((1/2 : ℝ)^q)^h) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 * (L : ℝ) + 1)^d * ((2 : ℝ)^d)^h) * ((2 : ℝ)^H * ((1/2 : ℝ)^q)^h) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [mul_pow ((2 : ℝ)^d)]; ring

end Q484.PackSeven
