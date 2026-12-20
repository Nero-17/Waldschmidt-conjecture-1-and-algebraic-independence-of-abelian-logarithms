import Q484.JointCrystal.Entry75GraphCofinite
import Q484.Crystal.TraceNoTwoTorsion
import Q484.JointCrystal.Entry75FromShort
namespace Q484.JointCrystal
open Filter Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 1200000
theorem entry75LocalChoose (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair)
    (surj : Function.Surjective exp) (ker : ∀ v, exp v = 0 ↔ v ∈ L.lattice)
    (param : ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn)
    (fc : AddMonoid.End W.toAffine.Point) {T : Bool × Bool → MvPolynomial Bool ℂ}
    (graph : represents W T fc) (good : W.toAffine.Point → Prop)
    (hg : ∀ᶠ P in cofinite, good P) :
    ∃ z w : ℂ, good (exp z) ∧ exp z ≠ 0 ∧ exp w = fc (exp z) ∧ exp w ≠ 0 ∧ ℘'[L] w ≠ 0 := by
  letI := infinite_affine_points W
  obtain ⟨P,hP,hn,_,hy⟩ := (hg.and ((entry75GraphCofinite graph).eventually
    (trace_no_two_torsion W.toAffine 0))).exists
  obtain ⟨z,rfl⟩ := surj P
  obtain ⟨w,hw⟩ := surj (fc (exp z))
  have nw : exp w ≠ 0 := hw ▸ hn
  refine ⟨z,w,hP,fun e => hn (by rw [e,map_zero]),hw,nw,?_⟩
  obtain ⟨h,he⟩ := param w (mt (ker w).mpr nw)
  rw [← hw,he] at hy
  intro hz
  apply hy
  change 2 * ((℘'[L] w - W.a₁ * (℘[L] w - W.b₂ / 12) - W.a₃) / 2) +
    W.a₁ * (℘[L] w - W.b₂ / 12) + W.a₃ = 0
  rw [hz]
  ring
#print axioms entry75LocalChoose
end Q484.JointCrystal
