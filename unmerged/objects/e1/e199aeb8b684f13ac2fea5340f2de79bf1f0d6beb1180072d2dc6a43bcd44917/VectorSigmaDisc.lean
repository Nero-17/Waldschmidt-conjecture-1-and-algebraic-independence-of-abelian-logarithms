import Q484.HeightFull.VectorPlaneParity
import Q484.HeightFull.SigmaDoubleCurve
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency true
open Q484.Height Q484.HeightGrid Filter Topology
set_option maxHeartbeats 470000
variable {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi)
include h

private theorem sigmaExtend {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (eq : ∀ x, S x ≠ 0 → f x = g x) (x : ℂ) : f x = g x := by
  by_cases hx : S x = 0
  · have hn : ∀ᶠ t in 𝓝[≠] x, f t = g t := by
      filter_upwards [(hasDerivAt_iff_tendsto_slope.mp (h.diff x).hasDerivAt).eventually_ne
        (h.simple x hx)] with t ht
      exact eq t (fun e => ht (by simp [slope_def_field,hx,e]))
    exact tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousAt.continuousWithinAt) (hg.continuousAt.continuousWithinAt) hn
  exact eq x hx

theorem vectorSigmaDiscGeneral {X Y : ℂ → ℂ}
    (difference : ∀ u v, S u ≠ 0 → S v ≠ 0 →
      S (u+v)*S (u-v) = (X v-X u)*(S u^2*S v^2))
    (dx : ∀ z, S z ≠ 0 → HasDerivAt X (Y z) z) :
    ∃ D : ℂ → ℂ, SlopeDisc S D X Y (fun z => deriv S z / S z) ⊤ := by
  obtain ⟨w,hw⟩ : ∃ w, S w ≠ 0 := by
    by_contra! he
    have hz : S = fun _ => 0 := funext he
    have := h.one
    rw [hz,deriv_const'] at this
    exact zero_ne_one this
  let D := fun z => X w * S z^2 - S (z+w)*S (z-w) / S w^2
  have cs := h.diff.continuous
  have cd : Continuous D := by
    exact (continuous_const.mul (cs.pow 2)).sub (((cs.comp (continuous_id.add continuous_const)).mul
      (cs.comp (continuous_id.sub continuous_const))).div_const _)
  have coord (z : ℂ) (hz : S z ≠ 0) : D z = X z * S z^2 := by
    unfold D
    rw [difference z w hz hw]
    field_simp
    ring
  have eq (x y : ℂ) : S (x+y)*S (x-y) = S x^2*D y - D x*S y^2 := by
    refine sigmaExtend h (f := fun u => S (u+y)*S (u-y))
      (g := fun u => S u^2*D y - D u*S y^2) ((cs.comp (continuous_id.add continuous_const)).mul (cs.comp (continuous_id.sub continuous_const))) (((cs.pow 2).mul continuous_const).sub (cd.mul continuous_const)) ?_ x
    intro u hu
    refine sigmaExtend h (f := fun v => S (u+v)*S (u-v))
      (g := fun v => S u^2*D v - D u*S v^2) ((cs.comp (continuous_const.add continuous_id)).mul (cs.comp (continuous_const.sub continuous_id))) ((continuous_const.mul cd).sub (continuous_const.mul (cs.pow 2))) ?_ y
    intro v hv
    rw [difference u v hu hv,coord u hu,coord v hv]
    ring
  have d0 : D 0 = 1 := by
    have e := eq w 0
    rw [h.zero,add_zero,sub_zero] at e
    apply mul_left_cancel₀ (pow_ne_zero 2 hw)
    linear_combination -e
  have odd (z : ℂ) : S (-z) = -S z := by
    refine sigmaExtend h (f := fun x => S (-x)) (g := fun x => -S x)
      (cs.comp continuous_id.neg) cs.neg ?_ z
    intro x hx
    have e := eq 0 x
    rw [h.zero,zero_add,zero_sub,d0] at e
    apply mul_left_cancel₀ hx
    linear_combination e
  refine ⟨D,by simp,fun x _ y _ => eq x y,fun z _ => odd z,h.zero,
    h.one ▸ (h.diff 0).hasDerivAt,fun z _ => coord z,?_,fun z _ => dx z,
    fun z _ hz => (h.ordinate_analytic difference dx z hz).differentiableAt,?_⟩
  · intro z _ hz
    rw [div_mul_cancel₀ _ hz]
    exact (h.diff z).hasDerivAt
  · intro z _ hz
    exact (((h.diff.analyticAt z).deriv).div (h.diff.analyticAt z) hz).differentiableAt

theorem vectorSigmaDisc (L : PeriodPair) (zero : ∀ z ∈ L.lattice, S z = 0)
    (difference : ∀ u v, S u ≠ 0 → S v ≠ 0 →
      S (u+v)*S (u-v) = (L.weierstrassP v-L.weierstrassP u)*(S u^2*S v^2)) :
    ∃ D : ℂ → ℂ, SlopeDisc S D L.weierstrassP L.derivWeierstrassP
      (fun z => deriv S z / S z) ⊤ := by
  apply vectorSigmaDiscGeneral h difference
  intro z hz
  have e := (L.analyticOnNhd_weierstrassP z (mt (zero z) hz)).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at e

#print axioms vectorSigmaDisc
end Q484.HeightFull
