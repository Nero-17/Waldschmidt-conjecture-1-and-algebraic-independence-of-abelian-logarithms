import Mathlib

namespace Q484.MixedSlots
open NumberField

variable {K A ι : Type*} [Field K] [NumberField K]

theorem threeGridIntegralOfFiniteN7 (x : K)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K),
      v.valuation K x ≤ 1) : IsIntegral ℤ x := by
  have hx : x ∈ (∅ : Set (IsDedekindDomain.HeightOneSpectrum
      (RingOfIntegers K))).integer K := fun v _ => h v
  rw [IsDedekindDomain.integer_empty] at hx
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp hx
  exact a.property

theorem threeGridFiniteIntegralN7 (z : A → ι × Fin 3 → K) (N : ℕ)
    (h : ∀ y i (j : Fin 3) (v : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K)),
      v.valuation K ((((12*N^4 : ℕ) : K)) * z y (i,j)) ≤ 1) :
    ∀ y i, IsIntegral ℤ (((12*N^4 : ℕ) : K) * z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4 : ℕ) : K) * z y (i,1)) ∧
      IsIntegral ℤ (((12*N^4 : ℕ) : K) * z y (i,2)) :=
  fun y i => ⟨threeGridIntegralOfFiniteN7 _ (h y i 0),
    threeGridIntegralOfFiniteN7 _ (h y i 1), threeGridIntegralOfFiniteN7 _ (h y i 2)⟩

#print axioms threeGridFiniteIntegralN7
end Q484.MixedSlots
