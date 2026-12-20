import Q484.HeightFull.SigmaDouble

namespace Q484.Height.SigmaPeriods
open Filter Topology
noncomputable section
variable {S X Y : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi)
    (difference : ∀ u v, S u ≠ 0 → S v ≠ 0 →
      S (u+v)*S (u-v) = (X v-X u)*(S u^2*S v^2))
    (dx : ∀ z, S z ≠ 0 → HasDerivAt X (Y z) z)

include h difference dx
theorem ordinate_analytic (z : ℂ) (hz : S z ≠ 0) : AnalyticAt ℂ Y z := by
  have hs : ∀ x, AnalyticAt ℂ S x := fun x => h.diff.analyticAt x
  have H : AnalyticAt ℂ (fun t => -S (2*t)/S t^4) z := by
    exact ((hs (2*z)).comp ((analyticAt_const (v := (2:ℂ))).mul analyticAt_id)).neg.div
      ((hs z).pow 4) (pow_ne_zero 4 hz)
  apply H.congr
  filter_upwards [(h.diff z).continuousAt.eventually_ne hz] with t ht
  simp [h.sigma_double difference dx t ht,ht]

theorem ordinate_derivative (g₂ g₃ : ℂ)
    (curve : ∀ t, S t ≠ 0 → Y t^2 = 4*X t^3-g₂*X t-g₃)
    (z : ℂ) (hz : S z ≠ 0) :
    deriv Y z = 6*X z^2-g₂/2 := by
  have an := h.ordinate_analytic difference dx z hz
  have eq (t : ℂ) (ht : S t ≠ 0) :
      Y t * (deriv Y t - (6*X t^2-g₂/2)) = 0 := by
    have lhs := (h.ordinate_analytic difference dx t ht).differentiableAt.hasDerivAt.pow 2
    have rhs := ((((dx t ht).pow 3).const_mul 4).sub ((dx t ht).const_mul g₂)).sub_const g₃
    have e := lhs.unique (rhs.congr_of_eventuallyEq (by
      filter_upwards [(h.diff t).continuousAt.eventually_ne ht] with w hw
      exact curve w hw))
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at e
    linear_combination (1/2:ℂ)*e
  by_cases hy : Y z = 0
  · have h₂ : S (2*z) = 0 := by rw [h.sigma_double difference dx z hz,hy]; ring
    have hn : deriv Y z ≠ 0 := by
      intro he
      have e := h.sigma_double_zero difference dx z hz an.differentiableAt h₂
      rw [he,neg_zero,zero_mul] at e
      exact h.simple _ h₂ ((mul_eq_zero.mp e).resolve_left two_ne_zero)
    have lhs := an.differentiableAt.hasDerivAt.mul
      (an.deriv.differentiableAt.hasDerivAt.sub ((((dx z hz).pow 2).const_mul 6).sub_const (g₂/2)))
    have e := lhs.unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq (by
      filter_upwards [(h.diff z).continuousAt.eventually_ne hz] with w hw
      exact eq w hw))
    simp only [Pi.sub_apply,hy,zero_mul,add_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (eq z hz)).resolve_left hy)

theorem sigma_double_curve (L : Type) [Field L] [Algebra L ℂ] (g₂ : L) (g₃ : ℂ)
    (curve : ∀ t, S t ≠ 0 → Y t^2 = 4*X t^3-algebraMap L ℂ g₂*X t-g₃)
    (z : ℂ) (hz : S z ≠ 0)
    (hx : ∃ a : L, algebraMap L ℂ a = X z)
    (hy : ∃ a : L, algebraMap L ℂ a = Y z) :
    ∃ a : L, algebraMap L ℂ a = sigmaLead S (2*z)/S z^4 := by
  refine h.sigma_double_algebraic difference dx L z hz
    (h.ordinate_analytic difference dx z hz).differentiableAt hy ?_
  intro _
  obtain ⟨a,ha⟩ := hx
  refine ⟨6*a^2-g₂/2,?_⟩
  rw [h.ordinate_derivative difference dx _ _ curve z hz,map_sub,map_mul,map_pow,
    map_div₀,map_ofNat,map_ofNat,ha]

end
end Q484.Height.SigmaPeriods
