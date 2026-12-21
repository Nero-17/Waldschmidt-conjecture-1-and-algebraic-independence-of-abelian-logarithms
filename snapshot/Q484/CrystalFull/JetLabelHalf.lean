import Q484.CrystalFull.JetLabelDouble
namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
def jetLabelCubicD {R : Type} [CommRing R] (W : WeierstrassCurve R) (t : R) :=
  12*t^2+2*W.b₂*t+2*W.b₄

variable {K : Type} [Field K] (W : WeierstrassCurve.Affine K) (x t : K)

theorem jetLabelHalf (u : (4:K) ≠ 0) (ht : jetLabelCubic W t = 0) :
    (x-t)*jetLabelCubic W x = jetLabelFlex W x ↔ 4*(x-t)^2 = jetLabelCubicD W t := by
  have eq : 4^2*((x-t)*jetLabelCubic W x - jetLabelFlex W x) =
      (4*(x-t)^2-jetLabelCubicD W t)^2 := by
    unfold jetLabelCubic jetLabelFlex jetLabelCubicD b₂ b₄ b₆ b₈ at *
    linear_combination (-32*x-16*t-4*(W.a₁^2+4*W.a₂))*ht
  rw [← sub_eq_zero,← mul_eq_zero_iff_left (pow_ne_zero 2 u),eq,
    sq_eq_zero_iff,sub_eq_zero]

variable [DecidableEq K]

theorem jetLabelTwo (y : K) (h : W.Nonsingular x y) :
    (2:ℕ) • (Point.some _ _ h : W.Point) = 0 ↔ jetLabelCubic W x = 0 := by
  rw [two_nsmul,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq,
    jetLabelCubic_eq W x y h.1,sq_eq_zero_iff,negY]
  constructor
  · intro e
    linear_combination e.2
  · intro e
    refine ⟨rfl,?_⟩
    linear_combination e

theorem jetLabelFourIff (y : K) (h : W.Nonsingular x y) (ne : y ≠ W.negY x y) :
    (4:ℕ) • (Point.some _ _ h : W.Point) = 0 ↔
      jetLabelCubic W (W.addX x x (W.slope x x y y)) = 0 := by
  rw [show (4:ℕ)=2*2 from rfl,mul_smul,two_nsmul (Point.some _ _ h : W.Point),
    Point.add_self_of_Y_ne ne,jetLabelTwo]

end Q484.CrystalFull
