import Q484.JointCrystal.Entry75Anchor25

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75AnchorEquation25 (i : Fin 3) [(E i).IsElliptic]
    (h₁ : (E i).a₁ = 0) (h₂ : (E i).a₂ = 0) (h₄ : (E i).a₄ = 0)
    (param : threeShiftParam d hi i) (u : ℂ) :
    pairCMShortEquationN6 d hi i u := by
  let W : WeierstrassCurve ℂ := ((E i).baseChange L).baseChange ℂ
  letI : W.IsElliptic := by
    constructor
    simp only [W,WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W:=E i)).map (algebraMap K L)).map (algebraMap L ℂ)
  refine ⟨W, inferInstance, (d i).exp, ?_, ?_, ?_, (d i).hexp, ?_, param⟩
  · change algebraMap L ℂ (algebraMap K L (E i).a₁) = 0
    rw [h₁,map_zero,map_zero]
  · change algebraMap L ℂ (algebraMap K L (E i).a₂) = 0
    rw [h₂,map_zero,map_zero]
  · change algebraMap L ℂ (algebraMap K L (E i).a₄) = 0
    rw [h₄,map_zero,map_zero]
  · intro z
    rw [(d i).exactness]
    change z ∈ Set.range (d i).Λ ↔ z ∈ ((threeShiftPair d hi i).lattice : Set ℂ)
    rw [threeShiftPeriods_range d hi i]

theorem entry75AnchorModel25 (i : Fin 3) [(E i).IsElliptic]
    (h₁ : (E i).a₁ = 0) (h₂ : (E i).a₂ = 0) (h₄ : (E i).a₄ = 0)
    (param : threeShiftParam d hi i) (u : ℂ) (hu : u^2 + u + 1 = 0) :
    pairCMShortModelN6 d hi i u ∧
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
        (d i).Λ (R 0 j,R 1 j)) ∧
      !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
        threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  have eqn := entry75AnchorEquation25 d hi i h₁ h₂ h₄ param u
  exact ⟨pairCMShortEquationN6.model d hi i u hu eqn, entry75Anchor25 d hi i u hu eqn⟩

#print axioms entry75AnchorModel25
end Q484.JointCrystal
