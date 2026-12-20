import Q484.JointCrystal.Entry75CMActual22
import Q484.Crystal.PairCMShortEquationN6

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 1700000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75Anchor25 (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (eqn : NeroFirstCopy.pairCMShortEquationN6 d hi i u) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
        (d i).Λ (R 0 j,R 1 j)) ∧
      !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
        threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  have rotate := NeroFirstCopy.pairCMShortEquationN6.rotate d hi i u hu eqn
  have lift (j : Fin 2) : ∃ x : ℤ × ℤ,
      (d i).Λ x = u * (d i).Λ (if j = 0 then (1,0) else (0,1)) := by
    apply ((d i).exactness _).mp
    apply rotate
    exact ((d i).exactness _).mpr ⟨_,rfl⟩
  choose x hx using lift
  let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun a j =>
    if a = 0 then (x j).1 else (x j).2
  have act (j : Fin 2) : u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
      (d i).Λ (R 0 j,R 1 j) := by
    simpa [R] using (hx j).symm
  exact ⟨R,act,entry75CMActual22 d hi i u hu R act⟩

#print axioms entry75Anchor25
end Q484.JointCrystal
