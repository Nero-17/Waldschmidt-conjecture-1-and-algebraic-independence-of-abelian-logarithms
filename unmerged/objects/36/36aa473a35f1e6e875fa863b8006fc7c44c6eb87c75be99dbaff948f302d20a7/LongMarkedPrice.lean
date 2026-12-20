import Q484.HeightFull.MarkedActualCurve
namespace Q484.HeightFull
open NumberField Q484.Height.MarkedProjection Q484.AddChange Real
variable {F I : Type} [Field F] [NumberField F] {K : I → Type}
set_option maxHeartbeats 1800000
theorem longMarkedPrice (v : FinitePlace F) (E : WeierstrassCurve F)
    (h₁ : v E.a₁ ≤ 1) (h₂ : v E.a₂ ≤ 1) (h₃ : v E.a₃ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    let R := log ((v (12:F))⁻¹) + r
    0 ≤ R ∧ (∀ x : F, v x ≤ exp r → v (x + E.b₂/12) ≤ exp R) ∧
      ∀ x y : F, v x ≤ exp r → v y ≤ exp r →
        v (y + (E.a₁*x + E.a₃)/2) ≤ exp R := by
  intro R
  have hl : 0 ≤ log ((v (12:F))⁻¹) := by
    simpa using integerLog_nonneg 12 v
  have he : exp R = (v (12:F))⁻¹ * exp r := by
    rw [show R = _ + r from rfl,exp_add,exp_log (show 0 < (v (12:F))⁻¹ from inv_pos.mpr (v.val.pos (by norm_num)))]
  have hp : exp r ≤ exp R := exp_le_exp.mpr (le_add_of_nonneg_left hl)
  have hi (n : ℕ) : v (n : F) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (map_add_le_max v _ _).trans (max_le ih (map_one v).le)
  have div12 (w : F) (hw : v w ≤ exp r) : v (w/12) ≤ exp R := by
    rw [div_eq_mul_inv,map_mul,map_inv₀,he,mul_comm]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  refine ⟨add_nonneg hl hr,fun x hx => (map_add_le_max v _ _).trans
    (max_le (hx.trans hp) (div12 _ ?_)),fun x y hx hy => (map_add_le_max v _ _).trans
    (max_le (hy.trans hp) ?_)⟩
  · unfold WeierstrassCurve.b₂
    refine (map_add_le_max v _ _).trans ((max_le ?_ ?_).trans (one_le_exp hr))
    · rw [map_pow]; exact pow_le_one₀ (by positivity) h₁
    · rw [map_mul]; exact mul_le_one₀ (by simpa using hi 4) (by positivity) h₂
  · rw [show (E.a₁*x + E.a₃)/2 = 6*(E.a₁*x + E.a₃)/12 by ring]
    apply div12
    rw [map_mul]
    refine (mul_le_of_le_one_left (by positivity) (by simpa using hi 6)).trans ?_
    refine (map_add_le_max v _ _).trans (max_le ?_ (h₃.trans (one_le_exp hr)))
    rw [map_mul]
    exact (mul_le_of_le_one_left (by positivity) h₁).trans hx
#print axioms longMarkedPrice
end Q484.HeightFull
