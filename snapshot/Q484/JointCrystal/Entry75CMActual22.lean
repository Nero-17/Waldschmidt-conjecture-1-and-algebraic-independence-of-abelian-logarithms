import Q484.JointCrystal.Entry75CMShift22
import Q484.JointCrystal.Entry75CMRotate22

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots
set_option maxHeartbeats 1700000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75CMActual22 (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (R : Matrix (Fin 2) (Fin 2) ℤ)
    (act : ∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
      (d i).Λ (R 0 j,R 1 j)) :
    !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
      threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  have stable : ∀ z ∈ (threeShiftPair d hi i).lattice,
      u*z ∈ (threeShiftPair d hi i).lattice := by
    intro z hz
    have h : z ∈ Set.range (d i).Λ := by rw [threeShiftPeriods_range d hi i]; exact hz
    obtain ⟨⟨m,n⟩,rfl⟩ := h
    change _ ∈ ((threeShiftPair d hi i).lattice : Set ℂ)
    rw [← threeShiftPeriods_range d hi i]
    refine ⟨m • (R 0 0,R 1 0) + n • (R 0 1,R 1 1),?_⟩
    rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,
      ← act 0,← act 1,entry75LatticeExpand (d i).Λ m n]
    simp only [if_true,show (1 : Fin 2) ≠ 0 by decide,if_false]
    ring
  exact entry75CMShift22 d hi i u hu R act
    (fun z _ _ => entry75CMRotate22 (threeShiftPair d hi i) u hu stable z)

#print axioms entry75CMActual22
end Q484.JointCrystal
