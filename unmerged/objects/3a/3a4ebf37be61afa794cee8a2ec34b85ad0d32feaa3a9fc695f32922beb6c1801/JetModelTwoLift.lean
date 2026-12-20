import Q484.CrystalFull.JetModelPreSimple
import Q484.CrystalFull.JetLabelHalfRoot
namespace Q484.CrystalFull
open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1200000
variable {A : Type} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)]
    [DecidableEq (ResidueField A)]

theorem jetModelTwoLift (W : WeierstrassCurve A) (unit : IsUnit (2:A))
    (x y : ResidueField A) (h : (W.map (residue A)).toAffine.Nonsingular x y)
    (ht : (2:ℕ) • (Point.some x y h : (W.map (residue A)).toAffine.Point) = 0) :
    ∃ a b : A, residue A a = x ∧ residue A b = y ∧ W.toAffine.Equation a b ∧
      2*b+W.a₁*a+W.a₃ = 0 := by
  have four : IsUnit (4:A) := by rw [show (4:A) = 2*2 by ring]; exact unit.mul unit
  have u : (4 : ResidueField A) ≠ 0 := by simpa only [map_ofNat] using (four.map (residue A)).ne_zero
  have e := (jetModelNotTwo _ x y h).mp ht
  have dc : jetLabelCubicD (W.map (residue A)) x ≠ 0 := by
    intro zero
    let D := W.map (residue A)
    have he : 2*y + D.a₁*x + D.a₃ = 0 := e
    change jetLabelCubicD D x = 0 at zero
    unfold jetLabelCubicD b₂ b₄ at zero
    have h' : D.toAffine.Nonsingular x y := h
    rw [nonsingular_iff'] at h'
    rcases h'.2 with hx | hy
    · apply hx
      apply mul_left_cancel₀ u
      simp only [mul_zero]
      linear_combination -zero + 2*D.a₁*he
    · exact hy he
  obtain ⟨a,ha,ra⟩ := jetLabelTwoRoot W four x ((jetLabelTwo _ _ _ h).mp ht) dc
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp unit
  let b := -(W.a₁*a+W.a₃)*v
  have hb : 2*b+W.a₁*a+W.a₃ = 0 := by
    unfold b
    linear_combination -(W.a₁*a+W.a₃)*hv
  have rb : residue A b = y := by
    apply mul_left_cancel₀ (show (2:ResidueField A) ≠ 0 by simpa only [map_ofNat] using (unit.map (residue A)).ne_zero)
    have t := congrArg (residue A) hb
    simp only [map_add,map_mul,map_ofNat,map_zero,ra] at t
    simp only [WeierstrassCurve.map] at e
    linear_combination t-e
  refine ⟨a,b,ra,rb,?_,hb⟩
  rw [equation_iff']
  apply four.mul_right_inj.mp
  rw [mul_zero]
  unfold jetLabelCubic b₂ b₄ b₆ at ha
  linear_combination (2*b+W.a₁*a+W.a₃)*hb-ha
end Q484.CrystalFull
