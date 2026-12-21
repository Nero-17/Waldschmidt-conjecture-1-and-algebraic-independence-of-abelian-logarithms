import Q484.JointCrystal.Entry75AnchorModel25
import Q484.MixedSlots.ThreeShiftUniform

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2400000

theorem entry75AnchorUniform25 {K : Type} [Field K] (L : Type) [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (count : TraceTorsionCount.{0} 0)
    (E : Fin 3 → WeierstrassCurve.Affine K) [∀ j, (E j).IsElliptic]
    (i : Fin 3) (h₁ : (E i).a₁ = 0) (h₂ : (E i).a₂ = 0) (h₄ : (E i).a₄ = 0) :
    ∃ (d : ∀ j, CurveBetti (E j) L)
      (hi : ∀ j, LinearIndependent ℝ ![(d j).Λ (1,0),(d j).Λ (0,1)]),
      (∀ j, threeShiftParam d hi j) ∧
      (∀ j, 0 < ((d j).Λ (1,0) / (d j).Λ (0,1)).im) ∧
      (∀ j, (threeShiftPeriods d hi j).det = 2 * Real.pi * Complex.I) ∧
      ∀ u : ℂ, u^2 + u + 1 = 0 → pairCMShortModelN6 d hi i u ∧
      ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
        (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
          (d i).Λ (R 0 j,R 1 j)) ∧
        !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
          threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  obtain ⟨d,hi,param,orient,det⟩ := threeShiftUniform L lattice uniform count E
  exact ⟨d,hi,param,orient,det,fun u hu => entry75AnchorModel25 d hi i h₁ h₂ h₄ (param i) u hu⟩

#print axioms entry75AnchorUniform25
end Q484.JointCrystal
