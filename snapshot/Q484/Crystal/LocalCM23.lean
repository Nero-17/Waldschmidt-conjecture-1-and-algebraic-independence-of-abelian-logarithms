import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Mathlib.Tactic.FinCases

namespace Q484.Crystal.NeroFirstCopy

theorem localCM23 {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (S : Subfield K) (J : H →ₗ[K] K) (u v : H) (π : K)
    (hπ : π ∈ S) (hu : J u ∈ S) (hv : J v ∈ S)
    (b : Fin 2 → H) (h₀ : b 0 = π⁻¹ • u) (h₁ : b 1 = π⁻¹ • u + π • v) :
    ∀ i : Fin 2, J (b i) ∈ S := by
  intro i
  fin_cases i
  · change J (b 0) ∈ S
    rw [h₀, map_smul, smul_eq_mul]
    exact S.mul_mem (S.inv_mem hπ) hu
  · change J (b 1) ∈ S
    rw [h₁, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact S.add_mem (S.mul_mem (S.inv_mem hπ) hu) (S.mul_mem hπ hv)

#print axioms localCM23

end Q484.Crystal.NeroFirstCopy
