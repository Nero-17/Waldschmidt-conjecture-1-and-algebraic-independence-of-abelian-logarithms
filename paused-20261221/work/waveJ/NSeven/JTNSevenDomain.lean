import Mathlib

namespace Q484.Main

variable {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V]
    [NormedSpace L V] [IsUltrametricDist V]
    {f : V → V} {q : L} {C r : ℝ}

theorem jtNSeven_iterate_bound (hC : 0 ≤ C) (hr : C * r < ‖q‖)
    (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2)
    {z : V} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖f^[n] z‖ ≤ ‖q‖ ^ n * ‖z‖ ∧ ‖f^[n] z‖ ≤ r := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have step : ∀ x : V, ‖x‖ ≤ r → ‖f x‖ ≤ ‖q‖ * ‖x‖ := by
      intro x hx
      have he : ‖f x - q • x‖ ≤ ‖q‖ * ‖x‖ := by
        refine (hf x hx).trans ?_
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hx hC).trans hr.le) (norm_nonneg _)
      calc
        ‖f x‖ = ‖(f x - q • x) + q • x‖ := by rw [sub_add_cancel]
        _ ≤ max ‖f x - q • x‖ ‖q • x‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ‖q‖ * ‖x‖ := max_le he (norm_smul q x).le
    rw [Function.iterate_succ_apply']
    have h := step _ ih.2
    constructor
    · exact h.trans (by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.1 (norm_nonneg _))
    · exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans ih.2)

theorem jtNSeven_normalized_step (hC : 0 ≤ C) (hr : C * r < ‖q‖)
    (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2)
    {z : V} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖(q ^ (n+1))⁻¹ • f^[n+1] z - (q ^ n)⁻¹ • f^[n] z‖ ≤
      C / ‖q‖ * ‖q‖ ^ n * ‖z‖ ^ 2 := by
  have hp : 0 < ‖q‖ := lt_of_le_of_lt (mul_nonneg hC ((norm_nonneg z).trans hz)) hr
  have hn := norm_pos_iff.mp hp
  obtain ⟨hb, hm⟩ := jtNSeven_iterate_bound hC hr hq hf hz n
  have cancel : (q ^ (n+1))⁻¹ * q = (q ^ n)⁻¹ := by
    rw [pow_succ, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
  calc
    _ = ‖(q ^ (n+1))⁻¹ • (f (f^[n] z) - q • f^[n] z)‖ := by
      rw [smul_sub, smul_smul, cancel, Function.iterate_succ_apply']
    _ ≤ (‖q‖ ^ (n+1))⁻¹ * (C * (‖q‖ ^ n * ‖z‖) ^ 2) := by
      rw [norm_smul, norm_inv, norm_pow]
      exact mul_le_mul_of_nonneg_left ((hf _ hm).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hC))
        (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp
      <;> ring

end Q484.Main
