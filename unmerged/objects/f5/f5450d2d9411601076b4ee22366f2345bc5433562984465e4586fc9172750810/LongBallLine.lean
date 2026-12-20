import Mathlib
namespace Q484.Height
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 3000000
private theorem trace_ball_add {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x+y‖ ≤ r :=
  (norm_add_le_max x y).trans (max_le hx hy)

private theorem trace_ball_mul {x y : K} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x*y‖ ≤ r*s := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

private theorem trace_ball_quad {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x^2+x*y+y^2‖ ≤ r^2 := by
  simp only [pow_two]
  exact trace_ball_add (trace_ball_add (trace_ball_mul hx hx) (trace_ball_mul hx hy))
    (trace_ball_mul hy hy)

private theorem trace_ball_sub_unit {x y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) :
    ‖x-y‖ = 1 := by
  have ne : ‖x‖ ≠ ‖-y‖ := by rw [hx,norm_neg]; exact hy.ne'
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm ne,hx,norm_neg,max_eq_left hy.le]

private theorem oneBoundMul {a b : K} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) :
    ‖a*b‖ ≤ r := by simpa only [one_mul] using trace_ball_mul ha hb

private theorem addUnit {x y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) :
    ‖x+y‖ = 1 := by
  simpa using trace_ball_sub_unit hx (show ‖-y‖ < 1 by rwa [norm_neg])

theorem longBallLine (E : WeierstrassCurve K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (z w u v : K)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r^3) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r^3)
    (eq1 : w = z^3+E.a₂*z^2*w+E.a₄*z*w^2+E.a₆*w^3-E.a₁*z*w-E.a₃*w^2)
    (eq2 : v = u^3+E.a₂*u^2*v+E.a₄*u*v^2+E.a₆*v^3-E.a₁*u*v-E.a₃*v^2) :
    ∃ l c : K, ‖l‖ ≤ r^2 ∧ ‖c‖ ≤ r^3 ∧ w = l*z+c ∧ v = l*u+c ∧
      l*(1-E.a₂*u^2-E.a₄*u*(w+v)-E.a₆*(w^2+w*v+v^2)+E.a₁*u+E.a₃*(w+v)) =
        z^2+z*u+u^2+E.a₂*(z+u)*w+E.a₄*w^2-E.a₁*w := by
  have small : r^3 ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr hr1.le (by decide : 1 ≤ 3)
  have strict : r^2 < 1 := pow_lt_one₀ hr hr1 (by decide)
  have hw' := hw.trans small
  have hv' := hv.trans small
  have hm {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a*b‖ ≤ r^2 := by
    rw [pow_two]; exact trace_ball_mul ha hb
  let D := 1-E.a₂*u^2-E.a₄*u*(w+v)-E.a₆*(w^2+w*v+v^2)+E.a₁*u+E.a₃*(w+v)
  let A := z^2+z*u+u^2+E.a₂*(z+u)*w+E.a₄*w^2-E.a₁*w
  have den : ‖D‖ = 1 := by
    have sq : ‖u^2‖ ≤ r^2 := by simpa only [pow_two] using hm hu hu
    exact addUnit (addUnit (trace_ball_sub_unit (trace_ball_sub_unit
      (trace_ball_sub_unit norm_one ((oneBoundMul h2 sq).trans_lt strict))
      ((hm (oneBoundMul h4 hu) (trace_ball_add hw' hv')).trans_lt strict))
      ((oneBoundMul h6 (trace_ball_quad hw' hv')).trans_lt strict))
      ((oneBoundMul h1 hu).trans_lt hr1))
      ((oneBoundMul h3 (trace_ball_add hw' hv')).trans_lt hr1)
  have nz : D ≠ 0 := norm_ne_zero_iff.mp (by rw [den]; exact one_ne_zero)
  let l := A/D
  have hl : l*D = A := div_mul_cancel₀ _ nz
  have bound : ‖l‖ ≤ r^2 := by
    unfold l A
    rw [norm_div,den,div_one,sub_eq_add_neg]
    refine trace_ball_add (trace_ball_add (trace_ball_add (trace_ball_quad hz hu)
      (hm (oneBoundMul h2 (trace_ball_add hz hu)) hw')) (oneBoundMul h4 ?_)) ?_
    · simpa only [pow_two] using hm hw' hw'
    · rw [norm_neg]
      exact oneBoundMul h1 (hw.trans (pow_le_pow_of_le_one hr hr1.le (by decide)))
  refine ⟨l,w-l*z,bound,?_,by ring,?_,hl⟩
  · rw [sub_eq_add_neg]
    apply trace_ball_add hw
    rw [norm_neg,show r^3 = r^2*r by ring]
    exact trace_ball_mul bound hz
  · apply mul_right_cancel₀ nz
    unfold D A at hl
    unfold D
    linear_combination eq2 - eq1 + (z-u)*hl
#print axioms longBallLine
end Q484.Height
