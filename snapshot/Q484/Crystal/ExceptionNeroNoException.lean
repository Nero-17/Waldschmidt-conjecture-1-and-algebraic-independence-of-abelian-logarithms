import Q484.Crystal.ExceptionPrimeBranches

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
variable (N : α → κ → Frame K)

/-- Only the lower half of 7.8 on singleton families is used by 7.9.
The comparison and the Betti realization may be chosen independently. -/
theorem exceptionNeroNoException
    (lower : ∀ i : α, (3 : Cardinal) ≤
      Algebra.trdeg k (periodField k (endoEntries N) {i})) :
    ∀ i (B : Frame K) (U : κ → Frame K), B.det ≠ 0 →
      (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) →
      (∀ d, B * N i d = U d * B) → ¬ cmHodgeLine k B := by
  intro i B U hd ha he
  apply cmHodgeFull k B hd U (N i) ha he
  have h := lower i
  have hi : (⋃ j ∈ ({i} : Finset α), endoEntries N j) = endoEntries N i := by
    ext z
    simp
  rw [periodField, hi] at h
  exact h

theorem exceptionNeroOfThreeRank
    (rank : ∀ s : Finset α, s.Nonempty →
      Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal)) :
    ∀ i (B : Frame K) (U : κ → Frame K), B.det ≠ 0 →
      (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) →
      (∀ d, B * N i d = U d * B) → ¬ cmHodgeLine k B := by
  apply exceptionNeroNoException k N
  intro i
  rw [rank {i} (Finset.singleton_nonempty i)]
  simp

#print axioms exceptionNeroNoException
#print axioms exceptionNeroOfThreeRank

/-- Realize the three matrix inputs on one space. The Betti lattice is
specified by its basis and the action coefficients over the ground field. -/
theorem exceptionNeroBettiBasis
    {V : Type} [AddCommGroup V] [Module K V]
    (deRham betti : Module.Basis (Fin 2) K V) (u : κ → Module.End K V)
    (coeff : κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ d j, u d (betti j) =
      ∑ a, algebraMap k K (coeff d a j) • betti a) :
    let B := LinearMap.toMatrix deRham betti (LinearMap.id : V →ₗ[K] V)
    let U := fun d => LinearMap.toMatrix betti betti (u d)
    B.det ≠ 0 ∧ (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) ∧
      ∀ d, B * LinearMap.toMatrix deRham deRham (u d) = U d * B := by
  intro B U
  refine ⟨?_, ?_, ?_⟩
  · have inv : B * LinearMap.toMatrix betti deRham (LinearMap.id : V →ₗ[K] V) = 1 := by
      unfold B
      rw [← LinearMap.toMatrix_comp]
      simp
    have h := congrArg Matrix.det inv
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  · intro d a b
    refine ⟨coeff d a b, ?_⟩
    fin_cases a <;> simp [U, LinearMap.toMatrix_apply, action, Fin.sum_univ_two,
      Finsupp.single_apply, Algebra.smul_def]
  · intro d
    unfold B U
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    rfl

#print axioms exceptionNeroBettiBasis
end Q484.Crystal
