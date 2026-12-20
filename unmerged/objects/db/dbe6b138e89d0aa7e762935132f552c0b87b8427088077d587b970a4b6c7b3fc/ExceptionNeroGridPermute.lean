import Q484.Crystal.ExceptionNeroGridAction

namespace Q484.Crystal
variable {I : Type} {n m : ℕ}

def neroGridPermute (σ : Fin n ≃ Fin m) : (Fin n → Fin 2) ≃ (Fin m → Fin 2) where
  toFun r := r ∘ σ.symm
  invFun r := r ∘ σ
  left_inv r := by funext j; simp
  right_inv r := by funext j; simp

theorem exceptionNeroGridPermute (port : Fin n → I) (port' : Fin m → I)
    (σ : Fin n ≃ Fin m) (h : ∀ j, port' (σ j) = port j)
    (g : I → NeroSL ℂ) (v : (Fin n → Fin 2) → ℂ) (r : Fin n → Fin 2) :
    neroGridAction port' g (v ∘ (neroGridPermute σ).symm) (neroGridPermute σ r) =
      neroGridAction port g v r := by
  have entry (s : Fin n → Fin 2) :
      neroGridMatrix port' g (neroGridPermute σ r) (neroGridPermute σ s) =
        neroGridMatrix port g r s := by
    rw [neroGridMatrix_apply, neroGridMatrix_apply,
      ← σ.prod_comp (fun j => (g (port' j)).val (neroGridPermute σ r j) (neroGridPermute σ s j))]
    simp [neroGridPermute, h]
  change (neroGridMatrix port' g).mulVec (v ∘ (neroGridPermute σ).symm) (neroGridPermute σ r) =
    (neroGridMatrix port g).mulVec v r
  simp only [Matrix.mulVec, dotProduct]
  rw [← (neroGridPermute σ).sum_comp (fun s =>
    neroGridMatrix port' g (neroGridPermute σ r) s * (v ∘ (neroGridPermute σ).symm) s)]
  simp only [entry, Function.comp_apply, Equiv.symm_apply_apply]

#print axioms exceptionNeroGridPermute
end Q484.Crystal
