import Q484.HeightComplex.MarkedSelfFund
namespace Q484.Height.FW

theorem markedWpBound (P : Periods)
    (per : ∀ k z, (∀ j, z ≠ period P j) → wp P (z + period P k) = wp P z)
    (reg : ∀ z, (∀ j, z ≠ period P j) → AnalyticAt ℂ (wp P) z)
    (pole : ∃ ε B : ℝ, 0 < ε ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < ε → ‖w^2 * wp P w‖ ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ z : ℂ,
      (∀ k, r ≤ ‖z - period P k‖) → ‖wp P z‖ ≤ C/r^2 := by
  let Λ : ℤ × ℤ →+ ℂ :=
    { toFun := period P
      map_zero' := by simp [period]
      map_add' := by intro k l; simp [period]; ring }
  obtain ⟨D,hD,cover⟩ := markedSelfFund Λ P (fun _ => rfl)
  obtain ⟨ε,B,hε,hB⟩ := pole
  let U := {x : ℂ | ∀ k, ε ≤ ‖x - Λ k‖}
  have closed : IsClosed U := by
    unfold U
    rw [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  have nz (x : ℂ) (hx : x ∈ U) (k) : x ≠ period P k := by
    have h := hx k
    exact sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le h))
  obtain ⟨M,hM⟩ := (hD.inter_right closed).exists_bound_of_continuousOn
    (f := wp P) (fun x hx => (reg x (nz x hx.2)).continuousAt.continuousWithinAt)
  refine ⟨max 1 (max B M), le_max_left _ _, ?_⟩
  intro r hr hr' z hz
  have off (k j : ℤ × ℤ) : z - Λ k ≠ period P j := by
    have h : 0 < ‖z - Λ (j+k)‖ := hr.trans_le (hz _)
    rw [map_add] at h
    intro e
    exact (sub_ne_zero.mp (norm_pos_iff.mp h)) (sub_eq_iff_eq_add.mp e)
  have shift (k) : wp P z = wp P (z - Λ k) := by
    have h : wp P (z - Λ k + Λ k) = _ := per k _ (off k)
    rwa [sub_add_cancel] at h
  apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
  by_cases hu : z ∈ U
  · obtain ⟨x,hx,k,hk⟩ := cover z
    have ex : z - Λ k = x := by rw [hk,add_sub_cancel_right]
    have hu' : x ∈ U := by
      intro j
      rw [← ex,sub_sub,← map_add]
      exact hu _
    rw [shift k,ex]
    calc
      _ ≤ ‖wp P x‖ * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hM x ⟨hx,hu'⟩
      _ ≤ _ := le_trans (le_max_right _ _) (le_max_right _ _)
  · change ¬ ∀ k, ε ≤ ‖z - Λ k‖ at hu
    push Not at hu
    obtain ⟨k,hk⟩ := hu
    have h := hB (z - Λ k) (norm_pos_iff.mp (hr.trans_le (hz k))) hk
    rw [norm_mul,norm_pow] at h
    rw [shift k,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hz k) 2)
      (norm_nonneg _)) (h.trans ((le_max_left _ _).trans (le_max_right _ _)))

#print axioms markedWpBound
end Q484.Height.FW
