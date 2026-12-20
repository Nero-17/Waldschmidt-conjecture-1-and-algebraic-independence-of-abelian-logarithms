import Q484.Crystal.ExceptionNeroModeColumn
import Q484.Crystal.ExceptionNeroWeightBlocks

namespace Q484.Crystal
open Matrix
variable {D I K : Type} [Fintype D] [Field K] {N : ℕ} {m : D → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) (port : D → I)
    (tag : ∀ a, Fin (m a) → Fin 4) (u : ∀ a, NeroBalanced (m a))

theorem exceptionNeroWeightTrue (p q : Fin 4 → K × K)
    (s : I → K) (hs : ∀ i, s i ≠ 0)
    (T : I → Fin 4 → Matrix (Fin 2) (Fin 2) K) (X : I → Matrix (Fin 2) (Fin 2) K)
    (hT : ∀ i l, T i l = !![s i,0;0,(s i)⁻¹] * (neroModeMatrix p q l * X i))
    (x : (Fin N → Fin 2) → K) :
    (∑ col : Fin N → Fin 2, x col * ∏ a, ∏ j, T (port a) (tag a j)
      ((u a).val j) (col (e ⟨a,j⟩))) =
    ∑ col : Fin N → Fin 2, x col * ∏ a, ∏ j, (neroModeMatrix p q (tag a j) * X (port a))
      ((u a).val j) (col (e ⟨a,j⟩)) := by
  refine Finset.sum_congr rfl fun col _ => congrArg (fun t => x col * t) ?_
  have reindex (A : I → Fin 4 → Matrix (Fin 2) (Fin 2) K) :
      (∏ j, A (port (e.symm j).1) (tag (e.symm j).1 (e.symm j).2)
        ((u (e.symm j).1).val (e.symm j).2) (col j)) =
      ∏ a, ∏ j, A (port a) (tag a j) ((u a).val j) (col (e ⟨a,j⟩)) := by
    let f (t : Σ a, Fin (m a)) (j : Fin N) :=
      A (port t.1) (tag t.1 t.2) ((u t.1).val t.2) (col j)
    change (∏ j, f (e.symm j) j) = _
    rw [← e.prod_comp (fun j => f (e.symm j) j), Fintype.prod_sigma]
    simp only [Equiv.symm_apply_apply, f]
  rw [← reindex T, ← reindex (fun i l => neroModeMatrix p q l * X i)]
  simp_rw [hT]
  exact exceptionNeroWeightBlocks e port u col s hs
    (fun j => neroModeMatrix p q (tag (e.symm j).1 (e.symm j).2) * X (port (e.symm j).1))

theorem exceptionNeroWeightTrueRead [DecidableEq D] (p q : Fin 4 → ℂ × ℂ)
    (s : I → ℂ) (hs : ∀ i, s i ≠ 0)
    (T : I → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (X : I → NeroSL ℂ)
    (hT : ∀ i l, T i l = !![s i,0;0,(s i)⁻¹] * (neroModeMatrix p q l * (X i).val))
    (x : (Fin N → Fin 2) → ℂ) :
    (∑ col : Fin N → Fin 2, x col * ∏ a, ∏ j, T (port a) (tag a j)
      ((u a).val j) (col (e ⟨a,j⟩))) =
    neroBlockRow e (fun a => neroModeAtom p q (tag a) (u a))
      (neroGridAction (fun j => port (e.symm j).1) X x) := by
  rw [exceptionNeroWeightTrue e port tag u p q s hs T (fun i => (X i).val) hT x]
  have hx : (∑ col, x col • (Pi.single col 1 : (Fin N → Fin 2) → ℂ)) = x := by
    funext col
    simp [Finset.sum_apply, Pi.single_apply]
  let L := (neroBlockRow e (fun a => neroModeAtom p q (tag a) (u a))).comp
    (neroGridAction (fun j => port (e.symm j).1) X)
  have ex := congrArg L hx
  simp only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
    exceptionNeroModeColumn] at ex
  exact ex

#print axioms exceptionNeroWeightTrue
#print axioms exceptionNeroWeightTrueRead
end Q484.Crystal
