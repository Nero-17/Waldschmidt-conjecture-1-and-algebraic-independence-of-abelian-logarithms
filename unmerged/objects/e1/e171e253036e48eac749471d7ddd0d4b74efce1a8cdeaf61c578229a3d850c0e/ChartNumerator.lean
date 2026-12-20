import Q484.HeightComplex.ChartBalls

namespace Q484.Height.MarkedProjection
open Filter Topology
variable {I : Type} {K : I → Type}
set_option maxHeartbeats 1600000

theorem EllipticChart.numerators (E : EllipticChart K) :
    ∃ U V : ℂ → ℂ, Continuous U ∧ Continuous V ∧
      ∀ z, E.S z ≠ 0 → E.X z = U z / E.S z ^ 2 ∧ E.Y z = V z / E.S z ^ 3 := by
  let U := fun z => deriv E.S z * deriv E.S z - deriv (deriv E.S) z * E.S z
  have hd : Differentiable ℂ (deriv E.S) := fun z => (E.hd.analyticAt z).deriv.differentiableAt
  have hdd : Differentiable ℂ (deriv (deriv E.S)) :=
    fun z => (hd.analyticAt z).deriv.differentiableAt
  have hu : Differentiable ℂ U := (hd.mul hd).sub (hdd.mul E.hd)
  have hx (z : ℂ) (hz : E.S z ≠ 0) : E.X z = U z / E.S z ^ 2 := by
    have h := (hd z).hasDerivAt.div (E.hd z).hasDerivAt hz
    have e := (E.hζ z hz).unique (h.congr_of_eventuallyEq (by
      filter_upwards [E.hd.continuous.continuousAt.eventually_ne hz] with w hw
      exact (E.hlog w hw).symm))
    unfold U
    rw [← neg_inj, e]
    ring
  let V := fun z => deriv U z * E.S z - 2 * U z * deriv E.S z
  have hdu : Continuous (deriv U) :=
    continuous_iff_continuousAt.mpr fun z => (hu.analyticAt z).deriv.continuousAt
  have hv : Continuous V :=
    (hdu.mul E.hd.continuous).sub ((continuous_const.mul hu.continuous).mul hd.continuous)
  refine ⟨U,V,hu.continuous,hv,fun z hz => ⟨hx z hz,?_⟩⟩
  have hs : HasDerivAt (fun w => E.S w ^ 2) (2 * E.S z * deriv E.S z) z := by
    simpa [Pi.pow_def] using (E.hd z).hasDerivAt.pow 2
  have h := (hu z).hasDerivAt.div hs (by exact pow_ne_zero 2 hz)
  have e := (E.hX z hz).unique (h.congr_of_eventuallyEq (by
    filter_upwards [E.hd.continuous.continuousAt.eventually_ne hz] with w hw
    exact hx w hw))
  rw [e]
  unfold V
  field_simp
  <;> ring

end Q484.Height.MarkedProjection
