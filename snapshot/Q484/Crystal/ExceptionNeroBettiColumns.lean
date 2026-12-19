import Q484.Crystal.ExceptionNeroBettiHodge

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal

theorem exceptionNeroBettiColumns
    (k : Type) [Field k] [CharZero k]
    {K α κ : Type} [Field K] [CharZero K] [Algebra k K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (deRham betti : ∀ i, Module.Basis (Fin 2) K (V i))
    (u : ∀ i, κ → Module.End K (V i))
    (N : α → κ → Frame K)
    (columns : ∀ i d j, u i d (deRham i j) =
      ∑ a, N i d a j • deRham i a)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, u i d (betti i j) =
      ∑ a, algebraMap k K (coeff i d a j) • betti i a)
    (lower : ∀ i : α, (3 : Cardinal) ≤ Algebra.trdeg k
      (periodField k (endoEntries N) {i})) :
    ∀ i, ¬ cmHodgeLine k (LinearMap.toMatrix (deRham i) (betti i)
      (LinearMap.id : V i →ₗ[K] V i)) := by
  have h : N = fun i d => LinearMap.toMatrix (deRham i) (deRham i) (u i d) := by
    funext i d
    ext a b
    fin_cases a <;> simp [LinearMap.toMatrix_apply, columns, Fin.sum_univ_two,
      Finsupp.single_apply]
  rw [h] at lower
  exact exceptionNeroBettiHodge k deRham betti u coeff action lower

#print axioms exceptionNeroBettiColumns
end Q484.Crystal
