import Q484.JointCrystal.Entry75AnchorModel25
namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75AnchorRoot26 (i : Fin 3) [(E i).IsElliptic]
    (h₁ : (E i).a₁ = 0) (h₂ : (E i).a₂ = 0) (h₄ : (E i).a₄ = 0)
    (param : threeShiftParam d hi i) (root : L) (hr : root^2 = -3) :
    ∃ u : ℂ, u^2 + u + 1 = 0 ∧ algebraMap L ℂ root = 1 + 2*u ∧
    pairCMShortModelN6 d hi i u ∧
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
        (d i).Λ (R 0 j,R 1 j)) ∧
      !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
        threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  let u : ℂ := (algebraMap L ℂ root - 1) / 2
  have h : (algebraMap L ℂ root)^2 = -3 := by rw [← map_pow,hr,map_neg,map_ofNat]
  have hu : u^2 + u + 1 = 0 := by
    unfold u
    linear_combination h / 4
  exact ⟨u,hu,by unfold u; ring,entry75AnchorModel25 d hi i h₁ h₂ h₄ param u hu⟩
#print axioms entry75AnchorRoot26
end Q484.JointCrystal
