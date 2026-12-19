import Mathlib
namespace Q484.JointCrystal
open Real
set_option maxHeartbeats 900000

theorem curveSampleArchScale (C L H C₀ : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hh : 1 ≤ H) (h₀ : 0 ≤ C₀) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ N : ℕ, 0 < N →
      let A := Ca*(1 + log N)
      ∃ r : ℝ, 0 ≤ r ∧ 4*(C₀+r) ≤ A ∧ C*N^2 ≤ exp r ∧ L*N ≤ exp A ∧ H*N ≤ exp A := by
  let D := max 1 (max C (max L H))
  have hD : 1 ≤ D := le_max_left _ _
  have hd := log_nonneg hD
  have hp : 0 < D := zero_lt_one.trans_le hD
  refine ⟨4*(C₀+log D+2),by positivity,?_⟩
  intro N hn A
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hlog := log_nonneg hn'
  let r := log D + 2 * log N
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : 4*(C₀+r) ≤ A := by
    unfold A r
    nlinarith [mul_nonneg (add_nonneg h₀ hd) hlog]
  have he : exp r = D*N^2 := by
    unfold r
    rw [exp_add,exp_log hp,two_mul,exp_add,exp_log (zero_lt_one.trans_le hn'),pow_two]
  have lin (X : ℝ) (hx : X ≤ D) : X*N ≤ exp A := by
    refine le_trans ?_ (exp_le_exp.mpr (show r ≤ A by linarith))
    rw [he]
    exact (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg N)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hp.le)
  refine ⟨r,hr,ha,?_,lin L ?_,lin H ?_⟩
  · rw [he]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
#print axioms curveSampleArchScale
end Q484.JointCrystal
