import Q484.CrystalFull.JetModelJinCoords
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelJinFirst (x y : k) (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) (m : ℕ) :
    let P : D.toAffine.Point := Point.some x y h
    let w : ℕ → k := fun i => jetModelWard D x y i
    (∀ i : ℕ, 0 < i → i < m+3 → i • P ≠ 0 ∧ w i ≠ 0) →
      ((m+3) • P = 0 ↔ w (m+3) = 0) := by
  intro P w prior
  have e := jetModelJinCoords D x y h d m (fun i hi hle => prior i hi (by omega))
  have ha := prior (m+1) (by omega) (by omega)
  have hb := prior (m+2) (by omega) (by omega)
  have ne : (m+2) • P ≠ P := by
    intro eq
    rw [show m+2=m+1+1 by omega,add_smul,one_smul] at eq
    exact ha.1 (add_right_cancel (eq.trans (zero_add P).symm))
  calc
    _ ↔ (m+2) • P = -P := by rw [show m+3=m+2+1 by omega,add_smul,one_smul,eq_neg_iff_add_eq_zero]
    _ ↔ x = affineCoords D.toAffine ((m+2) • P) false :=
      (or_iff_right ne).symm.trans (trace_slope_coordinate_iff D.toAffine P ((m+2) • P)
        (by simp [P]) hb.1).symm
    _ ↔ (x-affineCoords D.toAffine ((m+2) • P) false)*w (m+2)^2 = 0 := by
      rw [mul_eq_zero,or_iff_left (pow_ne_zero 2 hb.2),sub_eq_zero]
    _ ↔ _ := by rw [e,mul_eq_zero,or_iff_right ha.2]
end Q484.CrystalFull
