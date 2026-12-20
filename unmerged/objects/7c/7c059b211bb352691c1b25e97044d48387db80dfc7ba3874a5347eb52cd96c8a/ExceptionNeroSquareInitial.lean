import Q484.Stopping.Equation

namespace Q484.Crystal
open Q484.Stopping

variable {d₀ : ℕ}

def neroSquareUnit (w : Fin 2 → Fin d₀) : (Fin 2 → Fin d₀) → ℤ :=
  fun z => if w = z then 1 else 0

def neroSquareInitial (a : Fin d₀ → Fin 3) : Set ((Fin 2 → Fin d₀) → ℤ) :=
  {f | ∃ w : Fin 2 → Fin d₀,
    (a (w 0) ≠ a (w 1) ∧ f = neroSquareUnit w) ∨
    (a (w 0) = a (w 1) ∧ f = neroSquareUnit w - neroSquareUnit ![w 1,w 0])}

theorem exceptionNeroSquareBound (a : Fin d₀ → Fin 3) :
    ∀ f ∈ neroSquareInitial a, ∀ i, (f i).natAbs ≤ 1 := by
  rintro f ⟨w,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ i
  · unfold neroSquareUnit
    split <;> decide
  · simp only [Pi.sub_apply, neroSquareUnit]
    split <;> split <;> decide

theorem exceptionNeroSquareUnit (h : (Fin 2 → Fin d₀) → ℂ) (w : Fin 2 → Fin d₀) :
    integralForm ℂ (neroSquareUnit w) h = h w := by
  simp [integralForm_apply, neroSquareUnit]

theorem exceptionNeroSquareInitial (a : Fin d₀ → Fin 3) (h : (Fin 2 → Fin d₀) → ℂ)
    (support : ∀ w, a (w 0) ≠ a (w 1) → h w = 0)
    (symm : ∀ w, a (w 0) = a (w 1) → h w = h ![w 1,w 0]) :
    ∀ f ∈ neroSquareInitial a, integralForm ℂ f h = 0 := by
  rintro f ⟨w,⟨hne,rfl⟩ | ⟨he,rfl⟩⟩
  · exact (exceptionNeroSquareUnit h w).trans (support w hne)
  · simp only [integralForm_apply, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((exceptionNeroSquareUnit h w).trans
      ((symm w he).trans (exceptionNeroSquareUnit h ![w 1,w 0]).symm))

#print axioms exceptionNeroSquareBound
#print axioms exceptionNeroSquareInitial
end Q484.Crystal
