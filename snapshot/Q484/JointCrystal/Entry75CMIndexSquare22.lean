import Q484.JointCrystal.Entry75CMIndex22
import Q484.Crystal.ExceptionNeroFirstCMSquare

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75CMIndexSquare22 (i : Fin 3) (w₀ : L) (hw : w₀^2 = -3)
    (f : Point (((E i).baseChange L).baseChange ℂ) →+
      Point (((E i).baseChange L).baseChange ℂ))
    (hf : ∀ z, (d i).exp (((algebraMap L ℂ w₀ - 1)/2)*z) = f ((d i).exp z)) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      let C := (1 + (2 : ℕ) • R).map (Int.castRingHom ℚ)
      (∀ j : Fin 2, ((algebraMap L ℂ w₀ - 1)/2) *
        (d i).Λ (if j = 0 then (1,0) else (0,1)) = (d i).Λ (R 0 j,R 1 j)) ∧
      !![algebraMap L ℂ w₀, (0:ℂ); 0, -(algebraMap L ℂ w₀)] * threeShiftPeriods d hi i =
        threeShiftPeriods d hi i * C.map (Rat.castHom ℂ) ∧
      R^2 + R + 1 = 0 ∧ C*C = (-3:ℚ) • 1 := by
  obtain ⟨R,act,mat⟩ := entry75CMIndex22 d hi i w₀ hw f hf
  let C := (1 + (2 : ℕ) • R).map (Int.castRingHom ℚ)
  have cm : !![algebraMap L ℂ w₀, (0:ℂ); 0, -(algebraMap L ℂ w₀)] * threeShiftPeriods d hi i =
      threeShiftPeriods d hi i * C.map (Rat.castHom ℂ) := by
    rw [show Rat.castHom ℂ = algebraMap ℚ ℂ from Subsingleton.elim _ _]
    exact mat
  have hz : (algebraMap L ℂ w₀)^2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  have sq := NeroFirstCopy.firstCMSquare _ C _ hz (threeShiftPeriods_det d hi i) cm
  refine ⟨R,act,cm,?_,sq⟩
  ext a b
  apply (show Function.Injective (fun z : ℤ => (z : ℚ)) from Int.cast_injective)
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M a b) sq
  fin_cases a <;> fin_cases b <;>
    simp [C, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, two_smul] at h ⊢ <;>
    linear_combination h / 4

#print axioms entry75CMIndexSquare22
end Q484.JointCrystal
