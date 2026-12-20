import Q484.JointCrystal.Entry75GermData
import Q484.JointCrystal.Entry75GraphAll
import Q484.JointCrystal.Entry75GraphEval
import Q484.JointCrystal.Entry75GraphCofinite
import Q484.JointCrystal.Entry75ExpCofinite
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 2800000
theorem entry75CofiniteData {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]
    [Algebra F ℂ] (E : WeierstrassCurve F) [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (a : AddMonoid.End E.toAffine.Point)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hu : tracePullEval A a u)
    (T : Bool × Bool → MvPolynomial Bool F) (ha : represents E T a)
    (W : WeierstrassCurve ℂ) [W.IsElliptic] (f : AddMonoid.End W.toAffine.Point)
    (hf : represents W (MvPolynomial.map (algebraMap F ℂ) ∘ T) f)
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (t : F) (linear : ∀ z, exp (algebraMap F ℂ t*z) = f (exp z))
    (ne : ∃ z, exp z ≠ 0 ∧ exp (algebraMap F ℂ t*z) ≠ 0)
    (ev : E.toAffine.FunctionField → W.toAffine.Point → ℂ)
    (add : ∀ x y, ∀ᶠ P in cofinite, ev (x+y) P = ev x P + ev y P)
    (mul : ∀ x y, ∀ᶠ P in cofinite, ev (x*y) P = ev x P * ev y P)
    (const : ∀ x : F, ∀ᶠ P in cofinite, ev (algebraMap F E.toAffine.FunctionField x) P = algebraMap F ℂ x)
    (pointX : ∀ P ≠ 0, ev (traceGenericX E.toAffine) P = affineCoords W.toAffine P false)
    (pointY : ∀ P ≠ 0, ev (traceGenericY E.toAffine) P = affineCoords W.toAffine P true)
    (hd : ∀ z x, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev x (exp v)) w)
    (hx : ∀ v ∉ L.lattice, ev (traceGenericX E.toAffine) (exp v) = ℘[L] v - algebraMap F ℂ (E.b₂/12))
    (hy : ∀ v ∉ L.lattice, ev (2*traceGenericY E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₁*traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₃) (exp v) = ℘'[L] v)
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


  obtain ⟨px,py⟩ := entry75GraphEval E A a u hu T ha W f hf ev add mul const pointX pointY
  have sub := entry75GraphAll E ev f u add mul const (entry75GraphCofinite hf) px py
  have lim := entry75ExpCofinite L exp ker
  refine entry75GermData E u t exp L ker ne ev (fun z x y => (lim z).eventually (add x y))
    (fun z x y => (lim z).eventually (mul x y)) (fun z x => (lim z).eventually (const x)) hd hx hy ?_ coord
  intro z _ _ x
  filter_upwards [(lim z).eventually (sub x)] with w he
  rw [linear]
  exact he
#print axioms entry75CofiniteData
end Q484.JointCrystal
