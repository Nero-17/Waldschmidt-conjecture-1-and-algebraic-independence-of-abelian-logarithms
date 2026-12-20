import Q484.Crystal.AffineChart
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology WeierstrassCurve.Affine
set_option maxHeartbeats 900000
private theorem sameBranch (W : WeierstrassCurve ℂ) (P Q : W.toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : affineCoords W.toAffine P false = affineCoords W.toAffine Q false)
    (hn : affineCoords W.toAffine P true + affineCoords W.toAffine Q true +
      W.a₁*affineCoords W.toAffine P false + W.a₃ ≠ 0) : P = Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      change x = u at hx
      subst u
      change y + v + W.a₁*x + W.a₃ ≠ 0 at hn
      have e := (equation_iff ..).mp h.1
      have f := (equation_iff ..).mp g.1
      have he : (y-v)*(y+v+W.a₁*x+W.a₃) = 0 := by linear_combination e - f
      have hy := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
      subst v
      rfl

theorem entry75LocalSign (W : WeierstrassCurve ℂ) (P Q : ℂ → W.toAffine.Point)
    (eq : P 0 = Q 0)
    (hp : ∀ᶠ z in 𝓝 (0:ℂ), P z ≠ 0) (hq : ∀ᶠ z in 𝓝 (0:ℂ), Q z ≠ 0)
    (hx : ∀ᶠ z in 𝓝 (0:ℂ), affineCoords W.toAffine (P z) false = affineCoords W.toAffine (Q z) false)
    (cx : ContinuousAt (fun z => affineCoords W.toAffine (P z) false) 0)
    (cp : ContinuousAt (fun z => affineCoords W.toAffine (P z) true) 0)
    (cq : ContinuousAt (fun z => affineCoords W.toAffine (Q z) true) 0)
    (nz : 2*affineCoords W.toAffine (P 0) true +
      W.a₁*affineCoords W.toAffine (P 0) false + W.a₃ ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), P z = Q z := by
  have c : ContinuousAt (fun z => affineCoords W.toAffine (P z) true +
      affineCoords W.toAffine (Q z) true + W.a₁*affineCoords W.toAffine (P z) false + W.a₃) 0 :=
    ((cp.add cq).add (continuousAt_const.mul cx)).add continuousAt_const
  have ne : affineCoords W.toAffine (P 0) true + affineCoords W.toAffine (Q 0) true +
      W.a₁*affineCoords W.toAffine (P 0) false + W.a₃ ≠ 0 := by
    rw [← eq,← two_mul]
    exact nz
  filter_upwards [hp,hq,hx,c.tendsto.eventually_ne ne] with z p q x n
  exact sameBranch W _ _ p q x n
#print axioms entry75LocalSign
end Q484.JointCrystal
