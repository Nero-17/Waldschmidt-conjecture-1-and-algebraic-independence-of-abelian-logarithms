import Q484.JointCrystal.Entry75ComplexMultiplier
import Q484.JointCrystal.Entry75GermConstant
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 3000000
theorem entry75AlgebraicMultiplier {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : ℂ)
    {C : Type} [AddCommGroup C] (exp : ℂ →+ C)
    (ev : E.toAffine.FunctionField → C → ℂ) (z : ℂ)

    (L : PeriodPair) (hz : z ∉ L.lattice) (htz : t*z ∉ L.lattice)
    (ha : ∀ x y, ∀ᶠ w in 𝓝[≠] z, ev (x+y) (exp w) = ev x (exp w)+ev y (exp w))
    (hm : ∀ x y, ∀ᶠ w in 𝓝[≠] z, ev (x*y) (exp w) = ev x (exp w)*ev y (exp w))
    (hc : ∀ a : F, ∀ᶠ w in 𝓝[≠] z, ev (algebraMap F E.toAffine.FunctionField a) (exp w) = algebraMap F ℂ a)
    (hd : ∀ x, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev x (exp v)) w)
    (hx : ∀ v ∉ L.lattice, ev (traceGenericX E.toAffine) (exp v) = ℘[L] v - algebraMap F ℂ (E.b₂/12))
    (hy : ∀ v ∉ L.lattice, ev (2*traceGenericY E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₁*traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₃) (exp v) = ℘'[L] v)
    (pull : ∀ x, ∀ᶠ w in 𝓝[≠] z, ev (u x) (exp w) = ev x (exp (t*w)))
    (constants : ∀ x, KaehlerDifferential.D F E.toAffine.FunctionField x = 0 →
      ∃ a : F, algebraMap F E.toAffine.FunctionField a = x) : ∃ a : F, algebraMap F ℂ a = t := by
  let val := fun x w => ev x (exp w)
  obtain ⟨coef,add,sub,mul,sm,der⟩ := entry75GermDifferential F z val ha hm hc hd
  have near : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have one := entry75GermOmega E z val coef mul der ℘[L] ℘'[L]
    (near.mono hx) (near.mono hy) (near.mono (trace_period_dx L)) (entry75GermY L z hz)
  let ω := transportGenericForm E.toAffine (1,0)
  have span (d : KaehlerDifferential F E.toAffine.FunctionField) :
      ∃ a : E.toAffine.FunctionField, d = a • ω := by
    obtain ⟨a,he⟩ := entry75OmegaSpan E d
    exact ⟨a,he.symm⟩
  obtain ⟨c,he⟩ := entry75ComplexMultiplier E u t exp ev z L hz htz ha hm hc hd hx hy pull
  exact entry75GermConstant z val hm hc coef ω mul one span (KaehlerDifferential.D F E.toAffine.FunctionField)
    der constants c t he
#print axioms entry75AlgebraicMultiplier
end Q484.JointCrystal
