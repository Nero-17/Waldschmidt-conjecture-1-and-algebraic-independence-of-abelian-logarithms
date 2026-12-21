import Q484.Crystal.ExceptionNeroModeExpand

namespace Q484.Crystal

theorem exceptionNeroSignSum {N : ℕ} (s : Finset (Fin N)) (u : Fin N → Fin 2) :
    (∑ j ∈ s, if u j = 0 then (1 : ℤ) else -1) =
      ((s.filter fun j => u j = 0).card : ℤ) - (s.filter fun j => u j = 1).card := by
  have eq : (∑ j ∈ s, if u j = 0 then (1 : ℤ) else -1) =
      ∑ j ∈ s, ((if u j = 0 then (1 : ℤ) else 0) -
        (if u j = 1 then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize u j = t
    fin_cases t <;> decide
  rw [eq, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

theorem exceptionNeroGateBalancedCard {I : Type} [DecidableEq I] {N : ℕ}
    (word : Fin N → I × Fin 4) (u : Fin N → Fin 2) (i : I)
    (h : (∑ j, if (word j).1 = i then (if u j = 0 then (1 : ℤ) else -1) else 0) = 0) :
    ((Finset.univ.filter fun j => (word j).1 = i).filter fun j => u j = 0).card =
    ((Finset.univ.filter fun j => (word j).1 = i).filter fun j => u j = 1).card := by
  rw [← Finset.sum_filter, exceptionNeroSignSum, sub_eq_zero] at h
  exact_mod_cast h

theorem exceptionNeroGateBalanced {D I : Type} [Fintype D] [DecidableEq D]
    [DecidableEq I] {m : D → ℕ} {N : ℕ}
    (σ : (Σ a, Fin (m a)) ≃ Fin N) (port : D → I)
    (u : ∀ a, NeroBalanced (m a)) (i : I) :
    (∑ j : Fin N, if port (σ.symm j).1 = i then
      (if (u (σ.symm j).1).val (σ.symm j).2 = 0 then (1 : ℤ) else -1)
      else 0) = 0 := by
  rw [Equiv.sum_comp σ.symm (fun x => if port x.1 = i then
    (if (u x.1).val x.2 = 0 then (1 : ℤ) else -1) else 0), Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : port a = i
  · simp only [if_pos h]
    exact (exceptionNeroSignSum Finset.univ (u a).val).trans (by rw [(u a).property, sub_self])
  · simp [h]

#print axioms exceptionNeroGateBalanced
end Q484.Crystal
