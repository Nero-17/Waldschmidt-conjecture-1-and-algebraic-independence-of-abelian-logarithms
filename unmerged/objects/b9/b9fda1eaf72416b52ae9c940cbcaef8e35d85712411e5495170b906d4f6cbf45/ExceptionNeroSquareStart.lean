import Q484.Crystal.ExceptionNeroSquareSource
import Q484.Crystal.ExceptionNeroSquareInitial

namespace Q484.Crystal
open Q484.Stopping

theorem exceptionNeroSquareStart {d₀ : ℕ} (a : Fin d₀ → Fin 3)
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → ℂ) (u : Fin 2 → ℂ)
    (block : ∀ b i, a i ≠ b → ∀ j, E b i j = 0)
    (b : Fin 3) (ha : α b ≠ 0)
    (hu : ((E b).map (Rat.castHom ℂ)).mulVec u ≠ 0) :
    (∀ f ∈ neroSquareInitial a, integralForm ℂ f (neroSquareH E α u) = 0) ∧
    ∃ e : Fin 2 → Fin d₀, neroSquareH E α u e ≠ 0 := by
  have vanish (c : Fin 3) (i : Fin d₀) (hne : a i ≠ c) :
      ((E c).map (Rat.castHom ℂ)).mulVec u i = 0 := by
    simp [Matrix.mulVec, dotProduct, block c i hne]
  constructor
  · apply exceptionNeroSquareInitial
    · intro w hw
      unfold neroSquareH
      apply Finset.sum_eq_zero
      intro c _
      by_cases h : a (w 0) = c
      · rw [vanish c (w 1) (fun he => hw (h.trans he.symm)),mul_zero,mul_zero]
      · rw [vanish c (w 0) h,zero_mul,mul_zero]
    · intro w _
      unfold neroSquareH
      apply Finset.sum_congr rfl
      intro c _
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [mul_comm (((E c).map (Rat.castHom ℂ)).mulVec u (w 0)) _]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change ((E b).map (Rat.castHom ℂ)).mulVec u i ≠ 0 at hi
  have hbi : a i = b := by
    by_contra h
    exact hi (vanish b i h)
  refine ⟨fun _ => i,?_⟩
  unfold neroSquareH
  rw [Finset.sum_eq_single b]
  · exact mul_ne_zero ha (mul_ne_zero hi hi)
  · intro c _ hc
    rw [vanish c i (fun h => hc (h.symm.trans hbi)),zero_mul,mul_zero]
  · simp

#print axioms exceptionNeroSquareStart
end Q484.Crystal
