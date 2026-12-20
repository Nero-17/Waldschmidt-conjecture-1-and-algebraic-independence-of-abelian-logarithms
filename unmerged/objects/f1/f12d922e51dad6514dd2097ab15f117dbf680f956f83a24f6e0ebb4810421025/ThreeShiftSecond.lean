import Q484.MixedSlots.ThreeShiftDirection
namespace Q484.MixedSlots
open Q484.JointCrystal Q484.FourierCut Matrix
noncomputable section
set_option maxHeartbeats 1500000

variable (e : Fin 6 ≃ Fin 3 × Fin 2) (P : Fin 3 → Mat2 ℂ)

def threeShiftArgumentSecond (i : Fin 3) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := (threeShiftOmega e P).mulVec z (e.symm (i,1))
  map_add' := by intros; rw [Matrix.mulVec_add]; rfl
  map_smul' := by intros; rw [Matrix.mulVec_smul]; rfl

theorem threeShiftSecondDirection (hΩ : IsUnit (threeShiftOmega e P))
    (B : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 3) (j : Fin 6) :
    threeShiftArgumentSecond e P i (symbolDirections (threeShiftTangent e P * B)ᵀ j) =
      B (e.symm (i,1)) j := by
  have hτ : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hx : symbolDirections (threeShiftTangent e P * B)ᵀ j =
      fun k => ((threeShiftOmega e P)⁻¹ * B) k j := by
    funext k
    rw [symbolDirections,transpose_apply,threeShiftTangent,Matrix.smul_mul,Matrix.smul_apply,
      smul_eq_mul,mul_div_cancel_left₀ _ hτ]
  rw [hx]
  let x := fun k => ((threeShiftOmega e P)⁻¹ * B) k j
  have he : (threeShiftOmega e P).mulVec x (e.symm (i,1)) = B (e.symm (i,1)) j := by
    change (threeShiftOmega e P * ((threeShiftOmega e P)⁻¹ * B)) (e.symm (i,1)) j = _
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ),
      Matrix.one_mul]
  exact he

#print axioms threeShiftSecondDirection
end
end Q484.MixedSlots
