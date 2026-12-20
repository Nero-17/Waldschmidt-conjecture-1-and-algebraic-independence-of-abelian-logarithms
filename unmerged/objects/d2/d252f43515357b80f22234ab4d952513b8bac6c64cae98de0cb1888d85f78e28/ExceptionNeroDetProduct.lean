import Q484.Crystal.ExceptionNeroDetRead
namespace Q484.Crystal
variable {K I J : Type} [Field K]

def exceptionNeroBalanced (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) : K :=
    (M 0 0 * M 1 0 - M 1 0 * M 0 0) * x 0 +
    (M 0 1 * M 1 0 - M 1 1 * M 0 0) * x 1 +
    (M 0 0 * M 1 1 - M 1 0 * M 0 1) * y 0 +
    (M 0 1 * M 1 1 - M 1 1 * M 0 1) * y 1

variable (S : Finset I) (T : Finset J)
    (M : J → Matrix (Fin 2) (Fin 2) K) (hM : ∀ j ∈ T, (M j).det = 1)
    (x y : I → J → Fin 2 → K) (rest : I → K)
include hM

theorem exceptionNeroDetProduct :
    (∑ i ∈ S, (∏ j ∈ T, exceptionNeroBalanced (M j) (x i j) (y i j)) * rest i) =
    ∑ i ∈ S, (∏ j ∈ T, (exceptionNeroStepMap 1 K (x i j,y i j)).2.2.2 0) * rest i := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun v : K => v * rest i)
  exact Finset.prod_congr rfl (fun j hj => exceptionNeroDetRead (M j) (hM j hj) _ _)

theorem exceptionNeroDetProductZero
    (hsym : ∀ i ∈ S, ∃ j ∈ T, x i j 1 = y i j 0) :
    (∑ i ∈ S, (∏ j ∈ T, exceptionNeroBalanced (M j) (x i j) (y i j)) * rest i) = 0 := by
  rw [exceptionNeroDetProduct S T M hM x y rest]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨j,hj,he⟩ := hsym i hi
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero hj
  change (((1:ℕ):K) - ((0:ℕ):K)) * y i j 0 - (((0:ℕ):K)+1) * x i j 1 = 0
  simp [he]

#print axioms exceptionNeroDetProduct
#print axioms exceptionNeroDetProductZero
end Q484.Crystal
