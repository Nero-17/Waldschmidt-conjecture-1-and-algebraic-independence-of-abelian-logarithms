import Q484.Crystal.ExceptionMapOriginN6

namespace Q484.Crystal
open Module
variable {K D E H κ : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup E] [Module K E] [Module ℚ E] [IsScalarTower ℚ K E]
    [AddCommGroup H] [Module K H] [Module ℚ H] [IsScalarTower ℚ K H]

theorem exceptionBettiOriginN6 (k : Type) [Field k] [Algebra k K]
    (b : Basis (Fin 2) K H) (e : E ≃ₗ[K] H) (ρ : D →ₐ[ℚ] Module.End K E)
    (basis : κ → D) (coeff : κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ d j, e (ρ (basis d) (e.symm (b j))) =
      ∑ a, algebraMap k K (coeff d a j) • b a) :
    ∀ d a c, LinearMap.toMatrix b b (exceptionMapOriginN6 e ρ (basis d)) a c ∈
      Set.range (algebraMap k K) := by
  intro d a c
  refine ⟨coeff d a c, ?_⟩
  rw [LinearMap.toMatrix_apply]
  change _ = b.repr (e (ρ (basis d) (e.symm (b c)))) a
  rw [action]
  fin_cases a <;> simp [Fin.sum_univ_two, Finsupp.single_apply, Algebra.smul_def]

#print axioms exceptionBettiOriginN6
end Q484.Crystal
