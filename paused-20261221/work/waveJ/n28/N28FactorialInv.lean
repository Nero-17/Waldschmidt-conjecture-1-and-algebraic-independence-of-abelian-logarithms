import N28Scale
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K]

theorem factorialInvBound {p : ℕ} [Fact p.Prime]
    (hnorm : ∀ m : ℕ, m ≠ 0 → ‖(m : K)‖ = ‖(p : K)‖ ^ multiplicity p m)
    (n : ℕ) :
    ‖(n.factorial : K)⁻¹‖ ≤ (max 1 ‖(p : K)‖⁻¹) ^ n := by
  rw [norm_inv, hnorm _ (Nat.factorial_ne_zero n), ← inv_pow]
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left 1 _) (multiplicity_factorial_le p n))

theorem ordinaryColumns (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {p : ℕ} [Fact p.Prime]
    (hnorm : ∀ m : ℕ, m ≠ 0 → ‖(m : K)‖ = ‖(p : K)‖ ^ multiplicity p m)
    {a : K} (h0 : a ≠ 0) (h1 : a ≠ 1) (e : K) :
    ∃ (f df g dg : ℕ → K) (B : ℝ), LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
      f 0 = 1 ∧ g 0 = 0 ∧ df 0 = e ∧ dg 0 = 1 ∧ 1 ≤ B ∧
      ∀ n : ℕ, ∀ u ∈ [f, df, g, dg], ‖u n‖ ≤ max 1 ‖e‖ * B ^ n := by
  obtain ⟨f, df, g, dg, B, hf, hg, hf0, hg0, hdf, hdg, hB, h⟩ :=
    scaledColumns ultra h0 h1 e
  refine ⟨f, df, g, dg, max 1 ‖(p : K)‖⁻¹ * B, hf, hg, hf0, hg0, hdf, hdg,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hB, ?_⟩
  intro n u hu
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    ‖u n‖ = ‖(n.factorial : K)⁻¹‖ * ‖(n.factorial : K) * u n‖ := by
      rw [← norm_mul, inv_mul_cancel_left₀ hn]
    _ ≤ (max 1 ‖(p : K)‖⁻¹) ^ n * (max 1 ‖e‖ * B ^ n) :=
      mul_le_mul (factorialInvBound hnorm n) (h n u hu) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Q484.N28
