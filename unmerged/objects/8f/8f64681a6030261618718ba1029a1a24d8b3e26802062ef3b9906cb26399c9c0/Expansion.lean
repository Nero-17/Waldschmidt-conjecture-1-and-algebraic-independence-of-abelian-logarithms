import Q484.Tensor.Separation
namespace Q484.Tensor

def symmetricEntry (a b : Fin 3) (i j : Fin 3) : ℤ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

def symmetricFive (t : Fin 5) : Fin 3 → Fin 3 → ℤ :=
  ![symmetricEntry 0 1, symmetricEntry 0 2, symmetricEntry 1 1,
    symmetricEntry 1 2, symmetricEntry 2 2] t

theorem symmetricFive_bound (t : Fin 5) (i j : Fin 3) :
    |symmetricFive t i j| ≤ 1 := by
  fin_cases t <;> simp [symmetricFive,symmetricEntry] <;> split <;> norm_num

theorem sample_expansion (τ : ℂ) (z H : ℤ) (hp : (1 : ℂ)+H ≠ 0) (i j : Fin 3) :
    (1+(H:ℂ)) * (sepZ τ z - (((z:ℂ)^2+H*z)/(1+H)) • sepZ τ 1) i j =
    (((1-z)*(H+1+z)*symmetricEntry 0 0 i j : ℤ) : ℂ) * τ^2 +
    ((z*(z-1)*symmetricFive 0 i j + (1-z)*(H+1+z)*symmetricFive 1 i j : ℤ) : ℂ) * τ +
    ((z*(z-1)*(H*symmetricFive 2 i j+symmetricFive 3 i j) +
      (1-z)*(H+1+z)*symmetricFive 4 i j : ℤ) : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [symmetricFive,symmetricEntry,sepZ] <;> field_simp <;> ring

#print axioms sample_expansion
end Q484.Tensor
