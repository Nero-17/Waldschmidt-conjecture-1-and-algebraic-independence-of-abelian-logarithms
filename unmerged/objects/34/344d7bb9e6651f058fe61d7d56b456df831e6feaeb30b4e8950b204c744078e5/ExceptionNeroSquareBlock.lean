import Mathlib

namespace Q484.Crystal

variable {d₀ : ℕ} {R : Type} [CommRing R]

def neroSquareBlock (E : Fin 3 → Matrix (Fin d₀) (Fin 2) R)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) R)
    (B : Fin 3 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin d₀) (Fin d₀) R :=
  1 + ∑ i, E i * (B i - 1) * P i

theorem exceptionNeroSquareBlock (E : Fin 3 → Matrix (Fin d₀) (Fin 2) R)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) R)
    (B : Fin 3 → Matrix (Fin 2) (Fin 2) R)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0) (j : Fin 3) :
    neroSquareBlock E P B * E j = E j * B j := by
  rw [neroSquareBlock, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul,
    Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc (E j * (B j - 1)) (P j) (E j), hp, if_pos rfl,
      Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
    abel
  · intro i _ hij
    rw [Matrix.mul_assoc (E i * (B i - 1)) (P i) (E j), hp, if_neg hij, Matrix.mul_zero]
  · simp

#print axioms exceptionNeroSquareBlock
end Q484.Crystal
