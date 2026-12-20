import Q484.JointCrystal.Entry75RegularPoint
import Q484.JointCrystal.Entry75GermComp
import Q484.JointCrystal.Entry75GermY
import Q484.JointCrystal.Entry75GermOmega
import Q484.JointCrystal.Entry75GermDifferential
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 3000000
theorem entry75RegularGerm {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : F) (hol : pdPull u (transportGenericForm E.toAffine (1,0)) =
      t • transportGenericForm E.toAffine (1,0))
    {C : Type} [AddCommGroup C] (exp : ℂ →+ C)
    (ev : E.toAffine.FunctionField → C → ℂ) (z : ℂ)

    (L : PeriodPair) (hz : z ∉ L.lattice) (htz : algebraMap F ℂ t*z ∉ L.lattice)
    (ha : ∀ x y, ∀ᶠ w in 𝓝[≠] z, ev (x+y) (exp w) = ev x (exp w)+ev y (exp w))
    (hm : ∀ x y, ∀ᶠ w in 𝓝[≠] z, ev (x*y) (exp w) = ev x (exp w)*ev y (exp w))
    (hc : ∀ a : F, ∀ᶠ w in 𝓝[≠] z, ev (algebraMap F E.toAffine.FunctionField a) (exp w) = algebraMap F ℂ a)
    (hd : ∀ x, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev x (exp v)) w)
    (hx : ∀ v ∉ L.lattice, ev (traceGenericX E.toAffine) (exp v) = ℘[L] v - algebraMap F ℂ (E.b₂/12))
    (hy : ∀ v ∉ L.lattice, ev (2*traceGenericY E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₁*traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₃) (exp v) = ℘'[L] v)
    (pull : ∀ x, ∀ᶠ w in 𝓝[≠] z, ev (u x) (exp w) = ev x (exp (algebraMap F ℂ t*w)))
    (coord : ∀ v ∉ L.lattice, ev (traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField (E.b₂/12)) (exp v) = ℘[L] v) :
    ∃ R : KaehlerDifferential F E.toAffine.FunctionField → ℂ → Prop,
      (∀ x y a b, R x a → R y b → R (x - y) (a - b)) ∧
      (∀ x y a b, R x a → R y b → R (x + y) (a + b)) ∧
      (∀ (c : F) x a, R x a → R (c • x) (algebraMap F ℂ c * a)) ∧
      (∀ x a, R (KaehlerDifferential.D F E.toAffine.FunctionField x) a →
        HasDerivAt (fun w => regularEval exp (ev x) (exp w)) a z) ∧
      R (transportGenericForm E.toAffine (1,0)) 1 ∧
      R (transportGenericForm E.toAffine (-(E.b₂/12),1)) (-℘[L] z) ∧
      R (pdPull u (transportGenericForm E.toAffine (-(E.b₂/12),1))) (-(algebraMap F ℂ t)*℘[L] (algebraMap F ℂ t*z)) := by

  let val := fun x w => ev x (exp w)
  obtain ⟨coef,add,sub,mul,sm,der⟩ := entry75GermDifferential F z val ha hm hc hd
  have near : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have one := entry75GermOmega E z val coef mul der ℘[L] ℘'[L]
    (near.mono hx) (near.mono hy) (near.mono (trace_period_dx L)) (entry75GermY L z hz)
  have neg (x) : ∀ᶠ w in 𝓝[≠] z, ev (-x) (exp w) = -ev x (exp w) := by
    filter_upwards [ha (-x) x,hc 0] with w he h0
    rw [neg_add_cancel] at he
    rw [map_zero,map_zero] at h0
    exact neg_eq_of_add_eq_zero_right (he.symm.trans h0) |>.symm
  have ht : algebraMap F ℂ t ≠ 0 := by
    intro h
    apply htz
    rw [h,zero_mul]
    exact L.lattice.zero_mem
  let c := traceGenericX E.toAffine + algebraMap F E.toAffine.FunctionField (E.b₂/12)
  obtain ⟨h₁,h₂⟩ := entry75GermCoords (f := val c) (g := val (u c)) L ht hz htz coord (pull c)
  exact entry75RegularPoint E u t hol exp ev z coef add sub mul sm der neg hd one _ _ h₁ h₂
#print axioms entry75RegularGerm
end Q484.JointCrystal
