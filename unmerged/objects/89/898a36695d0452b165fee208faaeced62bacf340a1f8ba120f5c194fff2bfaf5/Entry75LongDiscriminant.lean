import Q484.CrystalFull.JetModelInvariant

namespace Q484.JointCrystal

theorem entry75LongDiscriminant (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    (W.c₄/12)^3 - 27*(W.c₆/216)^2 ≠ 0 := by
  have h : (W.c₄/12)^3 - 27*(W.c₆/216)^2 = W.Δ := by
    linear_combination (1 / 1728 : ℂ) * Q484.CrystalFull.jetModel_discriminant W
  exact h.trans_ne W.isUnit_Δ.ne_zero

#print axioms entry75LongDiscriminant
end Q484.JointCrystal
