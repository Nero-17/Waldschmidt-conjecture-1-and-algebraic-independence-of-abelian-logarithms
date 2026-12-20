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
theorem entry75ComplexMultiplier {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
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
    : ∃ c : E.toAffine.FunctionField, ∀ᶠ w in 𝓝[≠] z, ev c (exp w) = t := by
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
    (t) z htz hx hy (pull X) (pull Y)
  have span (d : KaehlerDifferential F E.toAffine.FunctionField) :
      ∃ a : E.toAffine.FunctionField, d = a • ω := by
    obtain ⟨a,he⟩ := entry75OmegaSpan E d
    exact ⟨a,he.symm⟩
  obtain ⟨c,hcω⟩ := span (pdPull u ω)
  have he : KaehlerDifferential.D F E.toAffine.FunctionField (u X) = u Y • (c • ω) := by
    rw [← hcω,← pdPull_smul,(entry75GenericOmega E).2,pdPull_D]
  have hyne : Y ≠ 0 := (entry75GenericOmega E).1
  have un := entry75GermNonzero z val hm hc (u Y) ((map_ne_zero u).mpr hyne)
  refine ⟨c,?_⟩
  filter_upwards [der (u X),mul (u Y) (c • ω),mul c ω,one,hder,un] with w hd' hm' ht ho hdv hne
  rw [he,hm',ht,ho,mul_one,hdv,mul_comm t] at hd'
  exact mul_left_cancel₀ hne hd'
#print axioms entry75ComplexMultiplier
end Q484.JointCrystal
