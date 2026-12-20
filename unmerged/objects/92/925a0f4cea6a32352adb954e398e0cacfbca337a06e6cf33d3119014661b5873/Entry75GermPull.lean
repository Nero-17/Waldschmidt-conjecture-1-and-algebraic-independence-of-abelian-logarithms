import Q484.JointCrystal.Entry75OmegaSpan
import Q484.JointCrystal.Entry75GermFaithful
import Q484.JointCrystal.Entry75GermDerivative
import Q484.JointCrystal.Entry75RegularPoint
import Q484.JointCrystal.Entry75GermComp
import Q484.JointCrystal.Entry75GermY
import Q484.JointCrystal.Entry75GermOmega
import Q484.JointCrystal.Entry75GermDifferential
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 3000000
theorem entry75GermPull {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : F)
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
    : pdPull u (transportGenericForm E.toAffine (1,0)) =
        t • transportGenericForm E.toAffine (1,0) := by
  let val := fun x w => ev x (exp w)
  obtain ⟨coef,add,sub,mul,sm,der⟩ := entry75GermDifferential F z val ha hm hc hd
  have near : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have one := entry75GermOmega E z val coef mul der ℘[L] ℘'[L]
    (near.mono hx) (near.mono hy) (near.mono (trace_period_dx L)) (entry75GermY L z hz)
  let X := traceGenericX E.toAffine
  let Y := 2*traceGenericY E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₁*traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₃
  let ω := transportGenericForm E.toAffine (1,0)
  have hder := entry75GermDerivative L val u X Y (algebraMap F ℂ (E.b₂/12))
    (algebraMap F ℂ t) z htz hx hy (pull X) (pull Y)
  have span (d : KaehlerDifferential F E.toAffine.FunctionField) :
      ∃ a : E.toAffine.FunctionField, d = a • ω := by
    obtain ⟨a,he⟩ := entry75OmegaSpan E d
    exact ⟨a,he.symm⟩
  apply entry75PullOmega E u t
  apply sub_eq_zero.mp
  apply entry75GermDifferentialFaithful z val hm hc coef ω mul one span
  filter_upwards [sub (KaehlerDifferential.D F E.toAffine.FunctionField (u X)) (u Y • (t • ω)),
    der (u X),mul (u Y) (t • ω),sm t ω,one,hder] with w hs hd' hm' ht ho he
  change coef (KaehlerDifferential.D F E.toAffine.FunctionField (u X) - u Y • (t • ω)) w = 0
  rw [hs,hd',hm',ht,ho,he]
  ring
#print axioms entry75GermPull
end Q484.JointCrystal
