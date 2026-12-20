import Q484.JointCrystal.Entry75CofiniteData
import Q484.JointCrystal.Entry75GermSmooth
import Q484.JointCrystal.Entry75XYDeriv
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 2800000
theorem entry75UniformData {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]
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
    (pointB : ∀ P ≠ 0, ev (traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField (E.b₂/12)) P =
      affineCoords W.toAffine P false + algebraMap F ℂ (E.b₂/12))
    (pointD : ∀ P ≠ 0, ev (2*traceGenericY E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₁*traceGenericX E.toAffine +
      algebraMap F E.toAffine.FunctionField E.a₃) P =
      2*affineCoords W.toAffine P true + algebraMap F ℂ E.a₁ * affineCoords W.toAffine P false +
        algebraMap F ℂ E.a₃)
    (unifX : ∀ v ∉ L.lattice, affineCoords W.toAffine (exp v) false =
      ℘[L] v - algebraMap F ℂ (E.b₂/12))
    (unifY : ∀ v ∉ L.lattice, 2*affineCoords W.toAffine (exp v) true +
      algebraMap F ℂ E.a₁*affineCoords W.toAffine (exp v) false + algebraMap F ℂ E.a₃ = ℘'[L] v) :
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


  have nz (v : ℂ) (h : v ∉ L.lattice) : exp v ≠ 0 := mt (ker v).mp h
  have hx (v : ℂ) (h : v ∉ L.lattice) := (pointX (exp v) (nz v h)).trans (unifX v h)
  have hy (v : ℂ) (h : v ∉ L.lattice) :
      2 * ev (traceGenericY E.toAffine) (exp v) +
        algebraMap F ℂ E.a₁ * ev (traceGenericX E.toAffine) (exp v) + algebraMap F ℂ E.a₃ = ℘'[L] v := by
    rw [pointX _ (nz v h),pointY _ (nz v h),unifY v h]
  refine entry75CofiniteData E A a u hu T ha W f hf exp L ker t linear ne ev add mul const
    pointX pointY ?_ hx (fun v h => (pointD _ (nz v h)).trans (unifY v h)) ?_
  · intro z
    have lim := entry75ExpCofinite L exp ker z
    obtain ⟨dx,dy⟩ := entry75XYDeriv L exp ker ev _ _ _ _ _ hx hy z
    exact entry75GermSmooth E z (fun x w => ev x (exp w)) (fun x y => lim.eventually (add x y))
      (fun x y => lim.eventually (mul x y)) (fun x => lim.eventually (const x)) dx dy
  · intro v h
    rw [pointB _ (nz v h),unifX v h,sub_add_cancel]
#print axioms entry75UniformData
end Q484.JointCrystal
