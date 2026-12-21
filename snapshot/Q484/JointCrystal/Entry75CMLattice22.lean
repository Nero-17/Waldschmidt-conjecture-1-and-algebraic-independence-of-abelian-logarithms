import Q484.JointCrystal.Entry75CMActual22
import Q484.JointCrystal.Entry75LatticeAction

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 1700000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75CMLattice22 (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (f : Point (((E i).baseChange L).baseChange ℂ) →+
      Point (((E i).baseChange L).baseChange ℂ))
    (hf : ∀ z, (d i).exp (u*z) = f ((d i).exp z)) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
        (d i).Λ (R 0 j,R 1 j)) ∧
      !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
        threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  obtain ⟨R,hR,_⟩ := entry75LatticeAction (d i).Λ (d i).exp (d i).hinj
    (d i).exactness u f hf
  have act (j : Fin 2) : u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
      (d i).Λ (R 0 j,R 1 j) :=
    (hR j).trans (entry75LatticeExpand (d i).Λ (R 0 j) (R 1 j)).symm
  exact ⟨R,act,entry75CMActual22 d hi i u hu R act⟩

#print axioms entry75CMLattice22
end Q484.JointCrystal
