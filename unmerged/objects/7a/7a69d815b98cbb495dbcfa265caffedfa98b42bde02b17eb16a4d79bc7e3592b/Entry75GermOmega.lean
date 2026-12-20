import Q484.JointCrystal.Entry75GenericOmega
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential Filter Topology
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (E : WeierstrassCurve F) [E.IsElliptic]
local notation "κ" => E.toAffine.FunctionField
theorem entry75GermOmega (z : ℂ) (val : κ → ℂ → ℂ)
    (coef : KaehlerDifferential F κ → ℂ → ℂ)
    (sm : ∀ (a : κ) x, ∀ᶠ w in 𝓝[≠] z, coef (a • x) w = val a w * coef x w)
    (diff : ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (D F κ x) w = deriv (val x) w)
    (p q : ℂ → ℂ)
    (hx : ∀ᶠ w in 𝓝[≠] z, val (traceGenericX E.toAffine) w =
      p w - algebraMap F ℂ (E.b₂/12))
    (hy : ∀ᶠ w in 𝓝[≠] z, val (2*traceGenericY E.toAffine +
      algebraMap F κ E.a₁*traceGenericX E.toAffine + algebraMap F κ E.a₃) w = q w)
    (hd : ∀ᶠ w in 𝓝[≠] z, HasDerivAt p (q w) w)
    (hn : ∀ᶠ w in 𝓝[≠] z, q w ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, coef (transportGenericForm E.toAffine (1,0)) w = 1 := by
  have h := sm (2*traceGenericY E.toAffine +
      algebraMap F κ E.a₁*traceGenericX E.toAffine + algebraMap F κ E.a₃)
      (transportGenericForm E.toAffine (1,0))
  rw [(entry75GenericOmega E).2] at h
  filter_upwards [h,diff (traceGenericX E.toAffine),hy,hd,hn,eventually_eventually_nhdsWithin.mpr hx,
    self_mem_nhdsWithin] with w he hdif hval hder hne hloc hw
  have hw' : w ≠ z := hw
  have hEq : val (traceGenericX E.toAffine) =ᶠ[𝓝 w]
      fun t => p t - algebraMap F ℂ (E.b₂/12) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hw')] at hloc
  rw [hdif,hval,hEq.deriv_eq,(hder.sub_const _).deriv] at he
  exact mul_left_cancel₀ hne (he.symm.trans (mul_one _).symm)
#print axioms entry75GermOmega
end Q484.JointCrystal

