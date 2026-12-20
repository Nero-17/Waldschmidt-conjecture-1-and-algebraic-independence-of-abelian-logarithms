import Q484.JointCrystal.Entry75RegularGerm
import Q484.JointCrystal.Entry75GermPull
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 3500000
theorem entry75GermData {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (t : F) {C : Type} [AddCommGroup C] (exp : ℂ →+ C)
    (L : PeriodPair) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ne : ∃ z, exp z ≠ 0 ∧ exp (algebraMap F ℂ t*z) ≠ 0)
    (ev : E.toAffine.FunctionField → C → ℂ)
    (ha : ∀ z x y, ∀ᶠ w in 𝓝[≠] z, ev (x+y) (exp w) = ev x (exp w)+ev y (exp w))
    (hm : ∀ z x y, ∀ᶠ w in 𝓝[≠] z, ev (x*y) (exp w) = ev x (exp w)*ev y (exp w))
    (hc : ∀ (z : ℂ) (a : F), ∀ᶠ w in 𝓝[≠] z, ev (algebraMap F E.toAffine.FunctionField a) (exp w) = algebraMap F ℂ a)
    (hd : ∀ z x, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev x (exp v)) w)
    (hx : ∀ v ∉ L.lattice, ev (traceGenericX E.toAffine) (exp v) = ℘[L] v - algebraMap F ℂ (E.b₂/12))
    (hy : ∀ v ∉ L.lattice, ev (2*traceGenericY E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₁*traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₃) (exp v) = ℘'[L] v)
    (pull : ∀ z, exp z ≠ 0 → exp (algebraMap F ℂ t*z) ≠ 0 → ∀ x, ∀ᶠ w in 𝓝[≠] z, ev (u x) (exp w) = ev x (exp (algebraMap F ℂ t*w)))
    (coord : ∀ v ∉ L.lattice, ev (traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField (E.b₂/12)) (exp v) = ℘[L] v) :
    pdPull u (transportGenericForm E.toAffine (1,0)) = t • transportGenericForm E.toAffine (1,0) ∧
    ∀ z, exp z ≠ 0 → exp (algebraMap F ℂ t*z) ≠ 0 →
    ∃ R : KaehlerDifferential F E.toAffine.FunctionField → ℂ → Prop,
      (∀ x y a b, R x a → R y b → R (x - y) (a - b)) ∧
      (∀ x y a b, R x a → R y b → R (x + y) (a + b)) ∧
      (∀ (c : F) x a, R x a → R (c • x) (algebraMap F ℂ c * a)) ∧
      (∀ x a, R (KaehlerDifferential.D F E.toAffine.FunctionField x) a →
        HasDerivAt (fun w => regularEval exp (ev x) (exp w)) a z) ∧
      R (transportGenericForm E.toAffine (1,0)) 1 ∧
      R (transportGenericForm E.toAffine (-(E.b₂/12),1)) (-℘[L] z) ∧
      R (pdPull u (transportGenericForm E.toAffine (-(E.b₂/12),1))) (-(algebraMap F ℂ t)*℘[L] (algebraMap F ℂ t*z)) := by


  obtain ⟨z,h0,hz⟩ := ne
  have htz := mt (ker _).mpr hz
  have hol := entry75GermPull E u t exp ev z L (mt (ker _).mpr h0) htz
    (ha z) (hm z) (hc z) (hd z) hx hy (pull z h0 hz)
  exact ⟨hol,fun w hw htw => entry75RegularGerm E u t hol exp ev w L
    (mt (ker _).mpr hw) (mt (ker _).mpr htw) (ha w) (hm w) (hc w) (hd w) hx hy
    (pull w hw htw) coord⟩
#print axioms entry75GermData
end Q484.JointCrystal
