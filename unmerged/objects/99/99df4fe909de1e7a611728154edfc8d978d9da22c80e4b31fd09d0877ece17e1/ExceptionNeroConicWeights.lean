import Q484.Crystal.ExceptionNeroConic
import Q484.Crystal.ExceptionNeroConicCross
import Q484.Crystal.ExceptionFourAlgebraicWeights

namespace Q484.Crystal

theorem exceptionNeroConicWeights {E : Type} [Field E] [NumberField E] [Algebra E ℂ]
    (x y w : E) (hw : w^2 = -3) (hxy : x ≠ 0 ∨ y ≠ 0) :
    let u : Fin 3 → E := ![x*y,(-4*x+3*y)*(-3*x-4*y),(-13*x+3*w*y)*(3*w*x-13*y)]
    ∃ α : Fin 3 → ℂ, (∀ i, IsAlgebraic ℚ (α i)) ∧ LinearIndependent ℚ α ∧
      ∑ i, α i * algebraMap E ℂ (u i) = 0 := by
  intro u
  obtain ⟨c,hc,ha⟩ := exceptionFourAlgebraicWeights E (Fin 3)
  let z := fun i => algebraMap E ℂ (u i)
  have hz (i : Fin 3) : IsAlgebraic ℚ (z i) := by
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ E ℂ)
      (Algebra.IsAlgebraic.isAlgebraic (u i))
  let α : Fin 3 → ℂ := ![c 1*z 2-c 2*z 1,c 2*z 0-c 0*z 2,c 0*z 1-c 1*z 0]
  refine ⟨α,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ((ha 1).mul (hz 2)).sub ((ha 2).mul (hz 1))
    · exact ((ha 2).mul (hz 0)).sub ((ha 0).mul (hz 2))
    · exact ((ha 0).mul (hz 1)).sub ((ha 1).mul (hz 0))
  · apply Fintype.linearIndependent_iff.mpr
    intro r h i
    let R := fun i => (r i : E)
    let v : Fin 3 → E := ![u 1*R 2-u 2*R 1,u 2*R 0-u 0*R 2,u 0*R 1-u 1*R 0]
    have eq : ∑ j, v j • c j = 0 := by
      rw [← h]
      simp [Fin.sum_univ_succ,v,R,α,z,Algebra.smul_def]
      ring
    have zero := Fintype.linearIndependent_iff.mp hc v eq
    by_contra hi
    have nr : R ≠ 0 := by
      intro e
      have hh : (r i : E) = 0 := congrFun e i
      exact hi (by exact_mod_cast hh)
    obtain ⟨l,hl⟩ := exceptionNeroConicCross u R nr
      (sub_eq_zero.mp (zero 0)) (sub_eq_zero.mp (zero 1)) (sub_eq_zero.mp (zero 2))
    exact exceptionNeroConic w x y l hw hxy (r 0) (r 1) (r 2)
      (congrFun hl 0) (congrFun hl 1) (congrFun hl 2)
  · simp [Fin.sum_univ_succ,α,z]
    ring

#print axioms exceptionNeroConicWeights
end Q484.Crystal
