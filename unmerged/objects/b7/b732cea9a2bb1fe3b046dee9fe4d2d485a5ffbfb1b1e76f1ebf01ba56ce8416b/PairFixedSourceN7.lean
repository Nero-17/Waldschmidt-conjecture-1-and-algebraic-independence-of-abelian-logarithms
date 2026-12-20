import Q484.Crystal.PairCMFourN7
import Q484.Crystal.ExceptionTwoRepN6

namespace Q484.Crystal

theorem pairFixedSourceN7 {K D E : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup E] [Module K E] [Module ℚ E] [IsScalarTower ℚ K E]
    [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4)
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (w : Module.Basis (Fin 2) K E) (ρ : D →ₐ[ℚ] Module.End K E)
    (d j : D) (z : k) (hz : z ≠ -z)
    (h₀ : ρ d (w 0) = algebraMap k K z • w 0)
    (h₁ : ρ d (w 1) = (-algebraMap k K z) • w 1)
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q) :
    let A := exceptionTwoRepN6 w ρ
    ∃ (M : Subring D) (j : D) (a b c : K),
      (∀ x : D, x ∈ Subring.closure (insert j (M : Set D))) ∧
      (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
      a ≠ b ∧ A j * !![a,0;0,b] = !![b,0;0,a] * A j ∧
      c ∈ (⊥ : IntermediateField k K) ∧ c ≠ 0 ∧
      A (j*j) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  let A := exceptionTwoRepN6 w ρ
  have diag : A d = !![algebraMap k K z,0;0,-algebraMap k K z] := by
    unfold A
    rw [exceptionTwoRepN6_apply]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [LinearMap.toMatrix_apply, h₀, h₁, Finsupp.single_apply]
  have hzK : algebraMap k K z ≠ -algebraMap k K z := by
    rw [← map_neg]
    exact (algebraMap k K).injective.ne hz
  obtain ⟨M,a,b,c,h⟩ := pairCMSpecialN7 k A d j
    (pairCMFourN7 dim A d j _ hzK diag anti q hq sq) z hz diag anti q hq sq
  exact ⟨M,j,a,b,c,h⟩

#print axioms pairFixedSourceN7
end Q484.Crystal
