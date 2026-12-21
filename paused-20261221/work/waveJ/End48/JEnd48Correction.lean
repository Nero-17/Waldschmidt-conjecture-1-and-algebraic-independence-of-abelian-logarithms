import Mathlib

namespace Q484.End48

theorem correctionIndependent {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : Fin 5 → V) (hv : LinearIndependent (ZMod 2) v) :
    LinearIndependent (ZMod 2) (![v 3 + v 4, v 2 + v 3] : Fin 2 → V) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  have hsum : ∑ i : Fin 5, (![0, 0, c 1, c 0 + c 1, c 0] : Fin 5 → ZMod 2) i • v i = 0 := by
    simp [Fin.sum_univ_succ, smul_add] at hc
    simp [Fin.sum_univ_succ, add_smul]
    exact Eq.trans (by abel) hc
  intro i
  fin_cases i
  · exact hv _ hsum 4
  · exact hv _ hsum 2

end Q484.End48
