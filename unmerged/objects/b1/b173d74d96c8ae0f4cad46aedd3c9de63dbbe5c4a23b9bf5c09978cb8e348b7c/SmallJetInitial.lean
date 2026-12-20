import Q484.HeightDisk.TranslateJet
namespace Q484.HeightDisk
open Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
theorem smallJetInitial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p : ℝ)^2) (hy : ‖y 0‖ ≤ (p : ℝ)^2)
    (hb : ‖b 0‖ ≤ (p : ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p : ℝ)^6)
    (hu : ‖u‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ‖v‖ ≤ (p : ℝ)^2) :
    ‖jetShift x u 0‖ ≤ (p:ℝ)^2 ∧ ‖jetShift y u 0‖ ≤ (p:ℝ)^2 ∧
    ‖jetShiftB b u v 0‖ ≤ (p:ℝ)^2 := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have h2 : 1 ≤ (p:ℝ)^2 := one_le_pow₀ h
  have bd := jet.bound h2 hx (hy.trans (le_self_pow₀ h2 (by decide))) hb
    (by rw [← pow_mul]; exact hg)
  have aux (a : ℕ → K) (ha : ‖a 0‖ ≤ (p:ℝ)^2)
      (bound : ∀ n, ‖a n‖ ≤ ((p:ℝ)^2)^(n+2)) : ‖jetShift a u 0‖ ≤ (p:ℝ)^2 := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro n
    rw [zero_add]
    by_cases hn : n = 0
    · subst n; simpa using ha
    rw [norm_mul,div_eq_mul_inv,norm_mul,norm_pow]
    refine (mul_le_mul (mul_le_mul (bound n) (Q484.Local.local_inverse_factorial_le p K n)
      (norm_nonneg _) (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hu n)
      (by positivity) (by positivity)).trans ?_
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_mul,← pow_add,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ h (by omega)
  refine ⟨aux x hx (fun n => (bd n).1.trans (pow_le_pow_right₀ h2 (by omega))),
    aux y hy (fun n => (bd n).2.1),?_⟩
  rw [jetShiftB,if_pos rfl]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (aux b hb (fun n => (bd n).2.2.trans (pow_le_pow_right₀ h2 (by omega)))) hv)
#print axioms smallJetInitial
end Q484.HeightDisk
