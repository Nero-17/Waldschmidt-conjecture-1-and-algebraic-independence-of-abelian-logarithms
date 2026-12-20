import Mathlib.Analysis.Real.Cardinality
import Q484.MixedSlots.ThreeShiftPeriods
import Q484.JointCrystal.Entry75QuasiShift
import Q484.JointCrystal.Entry75LatticeAction

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots
set_option maxHeartbeats 2000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

theorem entry75CMShift22 (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (R : Matrix (Fin 2) (Fin 2) ℤ)
    (act : ∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
      (d i).Λ (R 0 j,R 1 j))
    (rot : ∀ z, (d i).exp z ≠ 0 → (d i).exp (u*z) ≠ 0 →
      tracePeriodZeta (threeShiftPair d hi i) (u*z) =
        u^2 * tracePeriodZeta (threeShiftPair d hi i) z) :
    !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
      threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  obtain ⟨η,shift,h₀,h₁⟩ := threeShiftPeriods_shift d hi i
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have count : Set.Countable {z | (d i).exp z = 0} :=
    (Set.countable_range (d i).Λ).mono (fun z hz => ((d i).exactness z).mp hz)
  have bad := (count.union (count.preimage
    (show Function.Injective (fun z : ℂ => u*z) from fun _ _ h => mul_left_cancel₀ hn h)))
  obtain ⟨z,hz⟩ : ∃ z : ℂ, ¬ ((d i).exp z = 0 ∨ (d i).exp (u*z) = 0) := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact (bad.preimage Complex.ofReal_injective).mono (fun x _ => h (x : ℂ))
  have ker (x) := ((d i).exactness ((d i).Λ x)).mpr ⟨x,rfl⟩
  have second (j : Fin 2) :
      η (R 0 j,R 1 j) = u^2 * η (if j = 0 then (1,0) else (0,1)) := by
    let x : ℤ × ℤ := if j = 0 then (1,0) else (0,1)
    have ha : (d i).exp z ≠ 0 := fun h => hz (Or.inl h)
    have hb : (d i).exp (u*z) ≠ 0 := fun h => hz (Or.inr h)
    have hc : u * (d i).Λ x = (d i).Λ (R 0 j,R 1 j) := act j
    have h := rot (z + (d i).Λ x) (by rw [map_add,ker,add_zero]; exact ha)
      (by rw [mul_add,hc,map_add,ker,add_zero]; exact hb)
    rw [mul_add,hc,shift _ hb,shift _ ha,rot _ ha hb] at h
    change _ = u^2 * η x
    linear_combination h
  have row (j : Fin 2) :
      (1+2*u) * threeShiftPeriods d hi i 0 j =
        threeShiftPeriods d hi i 0 j + 2 * ((R 0 j : ℂ) * threeShiftPeriods d hi i 0 0 +
          (R 1 j : ℂ) * threeShiftPeriods d hi i 0 1) ∧
      -(1+2*u) * threeShiftPeriods d hi i 1 j =
        threeShiftPeriods d hi i 1 j + 2 * ((R 0 j : ℂ) * threeShiftPeriods d hi i 1 0 +
          (R 1 j : ℂ) * threeShiftPeriods d hi i 1 1) := by
    have h := act j
    have g := second j
    rw [entry75LatticeExpand (d i).Λ (R 0 j) (R 1 j)] at h
    rw [entry75LatticeExpand η (R 0 j) (R 1 j)] at g
    obtain ⟨a,b⟩ := threeShiftPeriods_row d hi i
    fin_cases j <;> simp [h₀,h₁,← a,← b] at h g ⊢ <;>
      constructor
    · linear_combination 2 * h
    · linear_combination -2 * g - 2 * threeShiftPeriods d hi i 1 0 * hu
    · linear_combination 2 * h
    · linear_combination -2 * g - 2 * threeShiftPeriods d hi i 1 1 * hu
  ext a j
  have h := row j
  fin_cases a <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,two_smul] at h ⊢ <;>
    first | linear_combination h.1 | linear_combination h.2

#print axioms entry75CMShift22
end Q484.JointCrystal

