import Q484.JointCrystal.Entry75CMLattice22

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75CMIndex22 (i : Fin 3) (w₀ : L) (hw : w₀^2 = -3)
    (f : Point (((E i).baseChange L).baseChange ℂ) →+
      Point (((E i).baseChange L).baseChange ℂ))
    (hf : ∀ z, (d i).exp (((algebraMap L ℂ w₀ - 1)/2)*z) = f ((d i).exp z)) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ j : Fin 2, ((algebraMap L ℂ w₀ - 1)/2) *
        (d i).Λ (if j = 0 then (1,0) else (0,1)) = (d i).Λ (R 0 j,R 1 j)) ∧
      !![algebraMap L ℂ w₀, (0:ℂ); 0, -(algebraMap L ℂ w₀)] * threeShiftPeriods d hi i =
        threeShiftPeriods d hi i *
          ((1 + (2 : ℕ) • R).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
  have hs : (algebraMap L ℂ w₀)^2 = -3 := by
    have e := congrArg (algebraMap L ℂ) hw
    rw [map_pow, map_neg] at e
    have e3 : algebraMap L ℂ (3 : L) = (3 : ℂ) := map_ofNat _ _
    rw [e3] at e
    exact e
  have hu : ((algebraMap L ℂ w₀ - 1)/2)^2 + (algebraMap L ℂ w₀ - 1)/2 + 1 = 0 := by
    linear_combination hs / 4
  obtain ⟨R,act,mat⟩ := entry75CMLattice22 d hi i _ hu f hf
  refine ⟨R,act,?_⟩
  have cast (T : Matrix (Fin 2) (Fin 2) ℤ) :
      (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = T.map (Int.castRingHom ℂ) := by
    ext a b
    simp
  rw [cast]
  rw [show 1 + 2*((algebraMap L ℂ w₀ - 1)/2) = algebraMap L ℂ w₀ by ring] at mat
  exact mat

#print axioms entry75CMIndex22
end Q484.JointCrystal
