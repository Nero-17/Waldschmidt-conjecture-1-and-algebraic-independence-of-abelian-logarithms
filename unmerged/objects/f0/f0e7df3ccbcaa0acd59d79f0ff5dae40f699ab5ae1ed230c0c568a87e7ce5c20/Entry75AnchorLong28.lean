import Q484.JointCrystal.Entry75AnchorRational26
namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2200000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ]
    {E : Fin 3 → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
theorem entry75AnchorLong28 (i : Fin 3) [(E i).IsElliptic]
    (h₁ : (E i).a₁ = 0) (h₂ : (E i).a₂ = 0) (h₄ : (E i).a₄ = 0)
    (param : threeShiftParam d hi i)
    (root : L) (hr : root^2 = -3) :
    ∃ u : ℂ, u^2 + u + 1 = 0 ∧ algebraMap L ℂ root = 1 + 2*u ∧
      pairCMShortModelN6 d hi i u ∧
      ∃ (R : Matrix (Fin 2) (Fin 2) ℤ) (C : Matrix (Fin 2) (Fin 2) ℚ),
        (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
          (d i).Λ (R 0 j,R 1 j)) ∧
        C = (1 + (2 : ℕ) • R).map (Int.castRingHom ℚ) ∧
        !![algebraMap L ℂ root, (0:ℂ); 0, -(algebraMap L ℂ root)] *
          threeShiftPeriods d hi i =
          threeShiftPeriods d hi i * C.map (Rat.castHom ℂ) ∧
        ∀ t : ℂ, !![algebraMap L ℂ root, (0:ℂ); 2 * algebraMap L ℂ root * t, -(algebraMap L ℂ root)] *
          (!![1,0;t,1] * threeShiftPeriods d hi i) =
          (!![1,0;t,1] * threeShiftPeriods d hi i) * C.map (Rat.castHom ℂ) := by
  obtain ⟨u,hu,hw,model,R,C,act,hC,cm⟩ :=
    entry75AnchorRational26 d hi i h₁ h₂ h₄ param root hr
  refine ⟨u,hu,hw,model,R,C,act,hC,cm,?_⟩
  intro t
  let w := algebraMap L ℂ root
  have changeBasis :
      !![w,0;2*w*t,-w] * !![1,0;t,1] =
        !![1,0;t,1] * !![w,0;0,-w] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  unfold w at changeBasis
  rw [← Matrix.mul_assoc, changeBasis, Matrix.mul_assoc, cm, Matrix.mul_assoc]
#print axioms entry75AnchorLong28
end Q484.JointCrystal
