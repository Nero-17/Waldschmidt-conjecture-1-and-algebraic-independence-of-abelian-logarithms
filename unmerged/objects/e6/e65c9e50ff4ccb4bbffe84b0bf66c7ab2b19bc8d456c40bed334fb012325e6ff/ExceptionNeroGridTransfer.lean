import Q484.Crystal.ExceptionNeroRatGrid

namespace Q484.Crystal
open MvPolynomial

/-- Both sides may contain coefficients of the common number field.
Evaluate at the complex grid first and transport to the chosen p-adic field. -/
theorem exceptionNeroGridTransfer {I E K : Type} [Finite I] [Field E] [CharZero E]
    [Field K] (σ : E →+* ℂ) (τ : E →+* K) (d : I → ℕ)
    (nodes : ∀ i, Fin (d i + 1) ↪ ℚ) (T U : MvPolynomial I E)
    (hd : ∀ i, (T-U).degreeOf i ≤ d i)
    (eq : ∀ b : ∀ i, Fin (d i + 1),
      eval₂Hom σ (fun i => (nodes i (b i) : ℂ)) T =
      eval₂Hom σ (fun i => (nodes i (b i) : ℂ)) U)
    (z : I → K) : eval₂Hom τ z T = eval₂Hom τ z U := by
  let e : ∀ i, Fin (d i + 1) ↪ E := fun i =>
    ⟨fun j => (nodes i j : E), fun _ _ h => (nodes i).injective (Rat.cast_injective h)⟩
  have zero : T-U = 0 := by
    refine neroGridZero d e _ hd ?_
    intro b
    let w := fun i => e i (b i)
    have ev : σ.comp (eval w) = eval₂Hom σ (fun i => (nodes i (b i) : ℂ)) := by
      ext
      · simp
      · simp [w,e]
        rename_i i
        change σ ((nodes i (b i) : ℚ) : E) = ((nodes i (b i) : ℚ) : ℂ)
        simp
    apply σ.injective
    change (σ.comp (eval w)) (T-U) = σ 0
    rw [ev, map_sub, eq b, sub_self, map_zero]
  rw [sub_eq_zero.mp zero]

#print axioms exceptionNeroGridTransfer
end Q484.Crystal


