import Q484.Crystal.ExceptionNeroModeExpand
namespace Q484.Crystal
noncomputable section

def neroModeMatrix {K : Type} (p q : Fin 4 → K × K) (i : Fin 4) : Matrix (Fin 2) (Fin 2) K :=
  !![(p i).1,(p i).2;(q i).1,(q i).2]

theorem exceptionNeroModeColumn {D I : Type} [Fintype D] [DecidableEq D]
    {N : ℕ} {m : D → ℕ} (e : (Σ a, Fin (m a)) ≃ Fin N)
    (p q : Fin 4 → ℂ × ℂ) (tag : ∀ a, Fin (m a) → Fin 4)
    (port : D → I) (g : I → NeroSL ℂ) (u : ∀ a, NeroBalanced (m a))
    (col : Fin N → Fin 2) :
    neroBlockRow e (fun a => neroModeAtom p q (tag a) (u a))
      (neroGridAction (fun j => port (e.symm j).1) g (Pi.single col 1)) =
    ∏ a, ∏ j, (neroModeMatrix p q (tag a j) * (g (port a)).val)
      ((u a).val j) (col (e ⟨a,j⟩)) := by
  let v (j : Fin N) (b : Fin 2) := (g (port (e.symm j).1)).val b (col j)
  have act : neroGridAction (fun j => port (e.symm j).1) g (Pi.single col 1) =
      fun r => ∏ j, v j (r j) := by
    funext r
    change (neroGridMatrix (fun j => port (e.symm j).1) g).mulVec (Pi.single col 1) r = _
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,neroGridMatrix_apply,v]
  rw [act,neroBlockRow_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [neroModeAtom,neroTensorRow_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [v,Equiv.symm_apply_apply,Matrix.mul_apply]
  generalize (u a).val j = r
  fin_cases r <;> rfl

#print axioms exceptionNeroModeColumn
end
end Q484.Crystal

