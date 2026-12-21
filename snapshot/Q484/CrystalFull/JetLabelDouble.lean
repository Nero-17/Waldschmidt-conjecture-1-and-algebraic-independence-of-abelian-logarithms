import Mathlib

namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1200000

def jetLabelCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) :=
  4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆

def jetLabelFlex {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) :=
  3*x^4 + W.b₂*x^3 + 3*W.b₄*x^2 + 3*W.b₆*x + W.b₈

variable {K : Type} [Field K] (W : WeierstrassCurve.Affine K) (x y : K)

theorem jetLabelCubic_eq (h : W.Equation x y) :
    jetLabelCubic W x = (2*y+W.a₁*x+W.a₃)^2 := by
  rw [equation_iff] at h
  unfold jetLabelCubic b₂ b₄ b₆
  linear_combination -4*h

variable [DecidableEq K]

theorem jetLabelDouble (h : W.Equation x y) (ne : y ≠ W.negY x y) :
    (x-W.addX x x (W.slope x x y y)) * jetLabelCubic W x = jetLabelFlex W x := by
  rw [jetLabelCubic_eq W x y h,addX,slope_of_Y_ne rfl ne,
    show 2*y+W.a₁*x+W.a₃ = y-W.negY x y by rw [negY]; ring]
  have hd := sub_ne_zero.mpr ne
  field_simp
  rw [equation_iff] at h
  unfold negY jetLabelFlex b₂ b₄ b₆ b₈
  linear_combination (12*x+W.a₁^2+4*W.a₂)*h

theorem jetLabelThreeIff (h : W.Nonsingular x y) (ne : y ≠ W.negY x y) :
    (3 : ℕ) • (Point.some x y h : W.Point) = 0 ↔ jetLabelFlex W x = 0 := by
  have hd : jetLabelCubic W x ≠ 0 := by
    rw [jetLabelCubic_eq W x y h.1]
    apply pow_ne_zero
    intro e
    apply ne
    rw [negY]
    linear_combination e
  rw [show (3:ℕ) = 2+1 from rfl,add_smul,one_smul,two_nsmul,
    Point.add_self_of_Y_ne ne,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq,
    ← jetLabelDouble W x y h.1 ne,mul_eq_zero,or_iff_left hd,sub_eq_zero]
  constructor
  · exact fun h' => h'.1.symm
  · intro he
    refine ⟨he.symm,?_⟩
    rw [addY,negAddY,← he,sub_self,mul_zero,zero_add]

end
end Q484.CrystalFull
