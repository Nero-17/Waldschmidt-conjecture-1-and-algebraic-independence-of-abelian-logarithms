import Mathlib

namespace Q484.Crystal

def neroSquareVector (l : Fin 3) : Fin 2 → ℚ := ![![1,0],![0,1],![1,1]] l

def neroSquareBasis {d₀ : ℕ} (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (l a : Fin 3) (w : Fin 2 → Fin d₀) : ℚ :=
  (E a).mulVec (neroSquareVector l) (w 0) * (E a).mulVec (neroSquareVector l) (w 1)

theorem exceptionNeroSquareBasis {d₀ : ℕ} (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → ℂ) (u : Fin 3 → Fin 2 → ℂ) :
    (fun w : Fin 2 → Fin d₀ => ∑ a, α a *
      (((E a).map (Rat.castHom ℂ)).mulVec (u a) (w 0) *
       ((E a).map (Rat.castHom ℂ)).mulVec (u a) (w 1))) ∈
      Submodule.span ℂ (Set.range fun t : Σ _ : Fin 3, Fin 3 =>
        fun i => (neroSquareBasis E t.1 t.2 i : ℂ)) := by
  let W := Submodule.span ℂ (Set.range fun t : Σ _ : Fin 3, Fin 3 =>
    fun i => (neroSquareBasis E t.1 t.2 i : ℂ))
  have mem (l a : Fin 3) : (fun i => (neroSquareBasis E l a i : ℂ)) ∈ W :=
    Submodule.subset_span ⟨⟨l,a⟩,rfl⟩
  let v := fun (a : Fin 3) (w : Fin 2 → Fin d₀) =>
    ((E a).map (Rat.castHom ℂ)).mulVec (u a) (w 0) *
    ((E a).map (Rat.castHom ℂ)).mulVec (u a) (w 1)
  have each (a : Fin 3) : v a ∈ W := by
    have decomp : v a =
        (u a 0 ^ 2 - u a 0 * u a 1) • (fun i => (neroSquareBasis E 0 a i : ℂ)) +
        (u a 1 ^ 2 - u a 0 * u a 1) • (fun i => (neroSquareBasis E 1 a i : ℂ)) +
        (u a 0 * u a 1) • (fun i => (neroSquareBasis E 2 a i : ℂ)) := by
      funext w
      simp [v, neroSquareBasis, neroSquareVector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.map_apply]
      ring
    rw [decomp]
    exact W.add_mem (W.add_mem (W.smul_mem _ (mem 0 a)) (W.smul_mem _ (mem 1 a)))
      (W.smul_mem _ (mem 2 a))
  have total : ∑ a, α a • v a ∈ W :=
    W.sum_mem fun a _ => W.smul_mem (α a) (each a)
  have eq : (∑ a, α a • v a) = fun w => ∑ a, α a * v a w := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq] at total
  exact total

#print axioms exceptionNeroSquareBasis
end Q484.Crystal
