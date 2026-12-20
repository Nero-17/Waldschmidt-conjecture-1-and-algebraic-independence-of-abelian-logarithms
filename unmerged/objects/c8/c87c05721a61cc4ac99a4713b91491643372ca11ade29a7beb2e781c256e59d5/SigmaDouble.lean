import Q484.HeightFull.SigmaPeriods

namespace Q484.Height.SigmaPeriods
open Filter Topology
noncomputable section

variable {S X Y : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi)
    (difference : ∀ u v, S u ≠ 0 → S v ≠ 0 →
      S (u+v)*S (u-v) = (X v-X u)*(S u^2*S v^2))
    (dx : ∀ z, S z ≠ 0 → HasDerivAt X (Y z) z)

include h difference dx
theorem sigma_double (z : ℂ) (hz : S z ≠ 0) :
    S (2*z) = -Y z*S z^4 := by
  have one : HasDerivAt S 1 0 := h.one ▸ (h.diff 0).hasDerivAt
  have plus := (h.diff (z+z+0)).hasDerivAt
  have lhs := (plus.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add (z+z))).mul one
  have sh (f : ℂ → ℂ) (b : ℂ) (e : HasDerivAt f b z) :
      HasDerivAt (fun t => f (z+t)) b 0 := by
    have e' : HasDerivAt f b (z+0) := by simpa using e
    simpa [Function.comp_def] using e'.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add z)
  have ds := sh S _ (h.diff z).hasDerivAt
  have rhs := ((sh X _ (dx _ hz)).const_sub (X z)).mul
    ((ds.pow 2).mul_const (S z^2))
  have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [ds.continuousAt.eventually_ne (by simpa using hz)] with t ht
    have e := difference (z+t) z ht hz
    rw [show z+t+z=z+z+t by ring,show z+t-z=t by ring] at e
    exact e))
  simp [h.zero] at eq
  rw [two_mul,eq]
  ring

theorem sigma_double_zero (z : ℂ) (hz : S z ≠ 0)
    (dy : DifferentiableAt ℂ Y z) (h₂ : S (2*z) = 0) :
    2 * deriv S (2*z) = -deriv Y z*S z^4 := by
  have yz : Y z = 0 := by
    rw [h.sigma_double difference dx z hz] at h₂
    exact neg_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (pow_ne_zero 4 hz))
  have lhs := (h.diff (2*z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul 2)
  have rhs := dy.hasDerivAt.neg.mul ((h.diff z).hasDerivAt.pow 4)
  have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [(h.diff z).continuousAt.eventually_ne hz] with t ht
    exact h.sigma_double difference dx t ht))
  simp [yz] at eq
  linear_combination eq

theorem sigma_double_algebraic (L : Type) [Field L] [Algebra L ℂ] (z : ℂ)
    (hz : S z ≠ 0) (dy : DifferentiableAt ℂ Y z)
    (hy : ∃ a : L, algebraMap L ℂ a = Y z)
    (hy' : S (2*z) = 0 → ∃ a : L, algebraMap L ℂ a = deriv Y z) :
    ∃ a : L, algebraMap L ℂ a = sigmaLead S (2*z)/S z^4 := by
  unfold sigmaLead
  split
  · rename_i h₂
    obtain ⟨a,ha⟩ := hy' h₂
    refine ⟨-a/2,?_⟩
    rw [map_div₀,map_neg,map_ofNat,ha]
    apply (eq_div_iff (pow_ne_zero 4 hz)).mpr
    linear_combination -(1/2:ℂ) * h.sigma_double_zero difference dx z hz dy h₂
  · obtain ⟨a,ha⟩ := hy
    refine ⟨-a,?_⟩
    rw [map_neg,ha,h.sigma_double difference dx z hz,mul_div_cancel_right₀ _ (pow_ne_zero 4 hz)]

end
end Q484.Height.SigmaPeriods
