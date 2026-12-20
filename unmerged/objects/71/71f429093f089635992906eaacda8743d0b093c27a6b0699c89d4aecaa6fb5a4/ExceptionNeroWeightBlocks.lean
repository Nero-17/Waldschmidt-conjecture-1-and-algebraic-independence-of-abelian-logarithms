import Q484.Crystal.ExceptionNeroModeExpand
import Q484.Crystal.ExceptionNeroWeightValue

namespace Q484.Crystal
open Matrix

theorem exceptionNeroWeightBlocks {D I K : Type} [Fintype D] [Field K]
    {N : ℕ} {m : D → ℕ} (e : (Σ a, Fin (m a)) ≃ Fin N)
    (port : D → I) (u : ∀ a, NeroBalanced (m a)) (col : Fin N → Fin 2)
    (s : I → K) (hs : ∀ i, s i ≠ 0) (A : Fin N → Matrix (Fin 2) (Fin 2) K) :
    (∏ j, (!![s (port (e.symm j).1),0;0,(s (port (e.symm j).1))⁻¹] * A j)
      ((u (e.symm j).1).val (e.symm j).2) (col j)) =
    ∏ j, A j ((u (e.symm j).1).val (e.symm j).2) (col j) := by
  have reindex (f : (Σ a, Fin (m a)) → Fin N → K) :
      (∏ j, f (e.symm j) j) = ∏ a, ∏ k : Fin (m a), f ⟨a,k⟩ (e ⟨a,k⟩) := by
    rw [← e.prod_comp (fun j => f (e.symm j) j), Fintype.prod_sigma]
    simp only [Equiv.symm_apply_apply]
  rw [reindex (fun t j => (!![s (port t.1),0;0,(s (port t.1))⁻¹] * A j)
        ((u t.1).val t.2) (col j)),
      reindex (fun t j => A j ((u t.1).val t.2) (col j))]
  refine Finset.prod_congr rfl fun a _ => ?_
  apply exceptionNeroWeightValue (fun _ => ()) (u a).val (fun k => col (e ⟨a,k⟩))
    (fun _ => s (port a)) (fun _ => hs (port a)) (fun k => A (e ⟨a,k⟩))
  intro i
  cases i
  simpa using (u a).property

#print axioms exceptionNeroWeightBlocks
end Q484.Crystal
